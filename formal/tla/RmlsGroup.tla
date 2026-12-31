----------------------------- MODULE RmlsGroup -----------------------------
(*
  Formal TLA+ model of the `rmls` atomic MLS Group state machine.
  Models:
    - Two-phase `StageCommit` (public & private `StagePrivateCommit`) + `MergeStagedCommit`
      with dynamic competing commits (`DsFinalize`) and strict base-state binding
    - Epoch monotonicity & revision monotonicity
    - Validate-first, mutate-last atomic error safety (`NonzeroPadding` zero ratchet burn)
    - Secret-tree forward secrecy, replay freedom, FIFO skipped-key eviction & own-ratchet refusal
    - Retained `pastEpochs` delayed-message decryption preserved across staged merges
    - Epoch-bound `SelfRemove` single-issuance retention + ghost `selfRemoveCount <= 1`
    - `ReInit` suspension blocking further sends, proposals, and commits
    - Competing commits & canonical convergence onto the DS-finalized winning Commit
*)
EXTENDS Integers, FiniteSets

CONSTANTS
    Members,       \* e.g. {0, 1}
    MaxEpoch,      \* e.g. 2
    MaxGen,        \* e.g. 2
    MaxSkipped,    \* e.g. 1
    MaxRev         \* e.g. 5

VARIABLES
    epoch,            \* [Members -> 0..MaxEpoch]
    revision,         \* [Members -> Nat]
    treeId,           \* [Members -> Nat]
    suspended,        \* [Members -> BOOLEAN]
    sentAppGen,       \* [Members -> 0..MaxGen]
    recvHighGen,      \* [Members -> [Members -> 0..MaxGen]]
    recvConsumed,     \* [Members -> [Members -> SUBSET (0..(MaxGen-1))]]
    deliveredApp,     \* [Members -> [Members -> SUBSET (0..(MaxGen-1))]] ghost: genuinely delivered gens
    skippedKeys,      \* [Members -> [Members -> SUBSET (0..(MaxGen-1))]]
    pastConsumed,     \* [Members -> [0..MaxEpoch -> [Members -> SUBSET (0..(MaxGen-1))]]]
    pendingCount,     \* [Members -> 0..2]
    selfRemoveIssued, \* [Members -> BOOLEAN]
    selfRemoveEpoch,  \* [Members -> -1..MaxEpoch]
    selfRemoveCount,  \* [Members -> 0..2] ghost counter: total SelfRemoves issued in current epoch
    stagedBaseEpoch,  \* [Members -> -1..MaxEpoch] (-1 = none staged)
    stagedBaseTree,   \* [Members -> Nat]
    stagedNextTree,   \* [Members -> Nat]
    stagedIsReinit,   \* [Members -> BOOLEAN]
    winningTree       \* [0..MaxEpoch -> Nat] (0 = undecided for future epoch)

vars == <<epoch, revision, treeId, suspended, sentAppGen, recvHighGen, recvConsumed,
          deliveredApp, skippedKeys, pastConsumed, pendingCount, selfRemoveIssued, selfRemoveEpoch,
          selfRemoveCount, stagedBaseEpoch, stagedBaseTree, stagedNextTree, stagedIsReinit,
          winningTree>>

CandidateTrees(e) == {100 + 2 * e, 100 + 2 * e + 1}

Init ==
    /\ epoch = [m \in Members |-> 0]
    /\ revision = [m \in Members |-> 0]
    /\ treeId = [m \in Members |-> 100]
    /\ suspended = [m \in Members |-> FALSE]
    /\ sentAppGen = [m \in Members |-> 0]
    /\ recvHighGen = [m \in Members |-> [s \in Members |-> 0]]
    /\ recvConsumed = [m \in Members |-> [s \in Members |-> {}]]
    /\ deliveredApp = [m \in Members |-> [s \in Members |-> {}]]
    /\ skippedKeys = [m \in Members |-> [s \in Members |-> {}]]
    /\ pastConsumed = [m \in Members |-> [e \in 0..MaxEpoch |-> [s \in Members |-> {}]]]
    /\ pendingCount = [m \in Members |-> 0]
    /\ selfRemoveIssued = [m \in Members |-> FALSE]
    /\ selfRemoveEpoch = [m \in Members |-> -1]
    /\ selfRemoveCount = [m \in Members |-> 0]
    /\ stagedBaseEpoch = [m \in Members |-> -1]
    /\ stagedBaseTree = [m \in Members |-> 0]
    /\ stagedNextTree = [m \in Members |-> 0]
    /\ stagedIsReinit = [m \in Members |-> FALSE]
    /\ winningTree = [e \in 0..MaxEpoch |-> IF e = 0 THEN 100 ELSE 0]

(* Evict oldest skipped keys (FIFO) if set exceeds MaxSkipped *)
RECURSIVE EvictOldest(_, _)
EvictOldest(S, cap) ==
    IF Cardinality(S) <= cap THEN S
    ELSE LET minK == CHOOSE x \in S : \A y \in S : x <= y
         IN EvictOldest(S \ {minK}, cap)

(* Send application message: blocked when suspended or pending proposals exist *)
SendApp(m) ==
    /\ suspended[m] = FALSE
    /\ pendingCount[m] = 0
    /\ sentAppGen[m] < MaxGen
    /\ sentAppGen' = [sentAppGen EXCEPT ![m] = @ + 1]
    /\ revision' = [revision EXCEPT ![m] = @ + 1]
    /\ UNCHANGED <<epoch, treeId, suspended, recvHighGen, recvConsumed, deliveredApp, skippedKeys,
                   pastConsumed, pendingCount, selfRemoveIssued, selfRemoveEpoch,
                   selfRemoveCount, stagedBaseEpoch, stagedBaseTree, stagedNextTree,
                   stagedIsReinit, winningTree>>

(* Receive valid application message (in-order or out-of-order with FIFO eviction).
   Own-ratchet skipped slots are strictly forbidden (s # m). *)
RecvAppValid(m, s, g) ==
    /\ suspended[m] = FALSE
    /\ s # m
    /\ epoch[m] = epoch[s]
    /\ treeId[m] = treeId[s]
    /\ g \in 0..(MaxGen - 1)
    /\ g < sentAppGen[s]
    /\ g \notin recvConsumed[m][s]
    /\ IF g >= recvHighGen[m][s] THEN
           LET added == { k \in recvHighGen[m][s]..(g - 1) : TRUE }
               evicted == EvictOldest(skippedKeys[m][s] \cup added, MaxSkipped)
           IN  /\ recvHighGen' = [recvHighGen EXCEPT ![m][s] = g + 1]
               /\ skippedKeys' = [skippedKeys EXCEPT ![m][s] = evicted]
               /\ recvConsumed' = [recvConsumed EXCEPT ![m][s] = @ \cup {g}]
               /\ deliveredApp' = [deliveredApp EXCEPT ![m][s] = @ \cup {g}]
               /\ revision' = [revision EXCEPT ![m] = @ + 1]
       ELSE
           /\ g \in skippedKeys[m][s]
           /\ skippedKeys' = [skippedKeys EXCEPT ![m][s] = @ \ {g}]
           /\ recvConsumed' = [recvConsumed EXCEPT ![m][s] = @ \cup {g}]
           /\ deliveredApp' = [deliveredApp EXCEPT ![m][s] = @ \cup {g}]
           /\ revision' = [revision EXCEPT ![m] = @ + 1]
           /\ UNCHANGED recvHighGen
    /\ UNCHANGED <<epoch, treeId, suspended, sentAppGen, pastConsumed, pendingCount,
                   selfRemoveIssued, selfRemoveEpoch, selfRemoveCount, stagedBaseEpoch,
                   stagedBaseTree, stagedNextTree, stagedIsReinit, winningTree>>

(* Receive delayed application message from a retained past epoch (never replays!) *)
RecvDelayedPastEpoch(m, e, s, g) ==
    /\ s # m
    /\ e \in 0..(MaxEpoch - 1)
    /\ e < epoch[m]
    /\ g \in 0..(MaxGen - 1)
    /\ g \notin pastConsumed[m][e][s]
    /\ pastConsumed' = [pastConsumed EXCEPT ![m][e][s] = @ \cup {g}]
    /\ revision' = [revision EXCEPT ![m] = @ + 1]
    /\ UNCHANGED <<epoch, treeId, suspended, sentAppGen, recvHighGen, recvConsumed, deliveredApp,
                   skippedKeys, pendingCount, selfRemoveIssued, selfRemoveEpoch,
                   selfRemoveCount, stagedBaseEpoch, stagedBaseTree, stagedNextTree,
                   stagedIsReinit, winningTree>>

(* NonzeroPadding & Replay rejection MUST leave ALL state untouched (validate-first!) *)
RecvNonzeroPadding(m, s, g) ==
    /\ s \in Members
    /\ g \in 0..(MaxGen - 1)
    /\ UNCHANGED vars

RecvReplayRejected(m, s, g) ==
    /\ g \in recvConsumed[m][s]
    /\ UNCHANGED vars

(* Queue an ordinary proposal *)
QueueProposal(m) ==
    /\ suspended[m] = FALSE
    /\ pendingCount[m] < 2
    /\ pendingCount' = [pendingCount EXCEPT ![m] = @ + 1]
    /\ revision' = [revision EXCEPT ![m] = @ + 1]
    /\ UNCHANGED <<epoch, treeId, suspended, sentAppGen, recvHighGen, recvConsumed, deliveredApp,
                   skippedKeys, pastConsumed, selfRemoveIssued, selfRemoveEpoch,
                   selfRemoveCount, stagedBaseEpoch, stagedBaseTree, stagedNextTree,
                   stagedIsReinit, winningTree>>

(* Issue local SelfRemove: at most ONCE per epoch (tracked by ghost selfRemoveCount) *)
IssueSelfRemove(m) ==
    /\ suspended[m] = FALSE
    /\ selfRemoveIssued[m] = FALSE
    /\ pendingCount[m] < 2
    /\ selfRemoveIssued' = [selfRemoveIssued EXCEPT ![m] = TRUE]
    /\ selfRemoveEpoch' = [selfRemoveEpoch EXCEPT ![m] = epoch[m]]
    /\ selfRemoveCount' = [selfRemoveCount EXCEPT ![m] = @ + 1]
    /\ pendingCount' = [pendingCount EXCEPT ![m] = @ + 1]
    /\ revision' = [revision EXCEPT ![m] = @ + 1]
    /\ UNCHANGED <<epoch, treeId, suspended, sentAppGen, recvHighGen, recvConsumed, deliveredApp,
                   skippedKeys, pastConsumed, stagedBaseEpoch, stagedBaseTree,
                   stagedNextTree, stagedIsReinit, winningTree>>

(* ClearPending drops queued proposals WITHOUT clearing epoch-bound SelfRemove guard *)
ClearPending(m) ==
    /\ suspended[m] = FALSE
    /\ pendingCount[m] > 0
    /\ pendingCount' = [pendingCount EXCEPT ![m] = 0]
    /\ revision' = [revision EXCEPT ![m] = @ + 1]
    /\ UNCHANGED <<epoch, treeId, suspended, sentAppGen, recvHighGen, recvConsumed, deliveredApp,
                   skippedKeys, pastConsumed, selfRemoveIssued, selfRemoveEpoch,
                   selfRemoveCount, stagedBaseEpoch, stagedBaseTree, stagedNextTree,
                   stagedIsReinit, winningTree>>

(* Phase 1a: Stage a public candidate commit (may compete with another candidate tree!) *)
StagePublicCommit(m, candTree, isReinit) ==
    /\ suspended[m] = FALSE
    /\ epoch[m] < MaxEpoch
    /\ candTree \in CandidateTrees(epoch[m] + 1)
    /\ stagedBaseEpoch' = [stagedBaseEpoch EXCEPT ![m] = epoch[m]]
    /\ stagedBaseTree' = [stagedBaseTree EXCEPT ![m] = treeId[m]]
    /\ stagedNextTree' = [stagedNextTree EXCEPT ![m] = candTree]
    /\ stagedIsReinit' = [stagedIsReinit EXCEPT ![m] = isReinit]
    /\ UNCHANGED <<epoch, revision, treeId, suspended, sentAppGen, recvHighGen,
                   recvConsumed, deliveredApp, skippedKeys, pastConsumed, pendingCount,
                   selfRemoveIssued, selfRemoveEpoch, selfRemoveCount, winningTree>>

(* Phase 1b: Stage a private commit (bumps revision for outbound/inbound handshake ratchet commit!) *)
StagePrivateCommit(m, candTree, isReinit) ==
    /\ suspended[m] = FALSE
    /\ epoch[m] < MaxEpoch
    /\ candTree \in CandidateTrees(epoch[m] + 1)
    /\ revision' = [revision EXCEPT ![m] = @ + 1]
    /\ stagedBaseEpoch' = [stagedBaseEpoch EXCEPT ![m] = epoch[m]]
    /\ stagedBaseTree' = [stagedBaseTree EXCEPT ![m] = treeId[m]]
    /\ stagedNextTree' = [stagedNextTree EXCEPT ![m] = candTree]
    /\ stagedIsReinit' = [stagedIsReinit EXCEPT ![m] = isReinit]
    /\ UNCHANGED <<epoch, treeId, suspended, sentAppGen, recvHighGen,
                   recvConsumed, deliveredApp, skippedKeys, pastConsumed, pendingCount,
                   selfRemoveIssued, selfRemoveEpoch, selfRemoveCount, winningTree>>

(* Delivery service finalizes at most ONE winning commit tree for epoch e *)
DsFinalize(e, candTree) ==
    /\ e \in 1..MaxEpoch
    /\ winningTree[e - 1] # 0
    /\ winningTree[e] = 0
    /\ candTree \in CandidateTrees(e)
    /\ winningTree' = [winningTree EXCEPT ![e] = candTree]
    /\ UNCHANGED <<epoch, revision, treeId, suspended, sentAppGen, recvHighGen,
                   recvConsumed, deliveredApp, skippedKeys, pastConsumed, pendingCount,
                   selfRemoveIssued, selfRemoveEpoch, selfRemoveCount,
                   stagedBaseEpoch, stagedBaseTree, stagedNextTree, stagedIsReinit>>

(* Phase 2: Merge staged commit — enforces strict base-state binding, DS canonical winner,
   and preserves live `pastConsumed` across staged merges! *)
MergeStagedCommit(m) ==
    /\ suspended[m] = FALSE
    /\ stagedBaseEpoch[m] = epoch[m]
    /\ stagedBaseTree[m] = treeId[m]
    /\ epoch[m] < MaxEpoch
    /\ LET nextE == epoch[m] + 1
       IN  /\ winningTree[nextE] = stagedNextTree[m]
           /\ epoch' = [epoch EXCEPT ![m] = nextE]
           /\ treeId' = [treeId EXCEPT ![m] = stagedNextTree[m]]
           /\ suspended' = [suspended EXCEPT ![m] = stagedIsReinit[m]]
           /\ revision' = [revision EXCEPT ![m] = @ + 1]
           /\ pastConsumed' = [pastConsumed EXCEPT ![m][epoch[m]] = recvConsumed[m]]
           /\ sentAppGen' = [sentAppGen EXCEPT ![m] = 0]
           /\ recvHighGen' = [recvHighGen EXCEPT ![m] = [s \in Members |-> 0]]
           /\ recvConsumed' = [recvConsumed EXCEPT ![m] = [s \in Members |-> {}]]
           /\ deliveredApp' = [deliveredApp EXCEPT ![m] = [s \in Members |-> {}]]
           /\ skippedKeys' = [skippedKeys EXCEPT ![m] = [s \in Members |-> {}]]
           /\ pendingCount' = [pendingCount EXCEPT ![m] = 0]
           /\ selfRemoveIssued' = [selfRemoveIssued EXCEPT ![m] = FALSE]
           /\ selfRemoveEpoch' = [selfRemoveEpoch EXCEPT ![m] = -1]
           /\ selfRemoveCount' = [selfRemoveCount EXCEPT ![m] = 0]
           /\ stagedBaseEpoch' = [stagedBaseEpoch EXCEPT ![m] = -1]
           /\ stagedBaseTree' = [stagedBaseTree EXCEPT ![m] = 0]
           /\ stagedNextTree' = [stagedNextTree EXCEPT ![m] = 0]
           /\ stagedIsReinit' = [stagedIsReinit EXCEPT ![m] = FALSE]
           /\ UNCHANGED <<winningTree>>

(* Stale or losing staged commit is rejected cleanly without mutating live group state *)
RejectStaleStaged(m) ==
    /\ stagedBaseEpoch[m] # -1
    /\ (stagedBaseEpoch[m] # epoch[m] \/ stagedBaseTree[m] # treeId[m]
        \/ (epoch[m] < MaxEpoch /\ winningTree[epoch[m] + 1] # 0
            /\ winningTree[epoch[m] + 1] # stagedNextTree[m]))
    /\ stagedBaseEpoch' = [stagedBaseEpoch EXCEPT ![m] = -1]
    /\ stagedBaseTree' = [stagedBaseTree EXCEPT ![m] = 0]
    /\ stagedNextTree' = [stagedNextTree EXCEPT ![m] = 0]
    /\ stagedIsReinit' = [stagedIsReinit EXCEPT ![m] = FALSE]
    /\ UNCHANGED <<epoch, revision, treeId, suspended, sentAppGen, recvHighGen,
                   recvConsumed, deliveredApp, skippedKeys, pastConsumed, pendingCount,
                   selfRemoveIssued, selfRemoveEpoch, selfRemoveCount, winningTree>>

Next ==
    \/ \E m \in Members : SendApp(m)
    \/ \E m \in Members, s \in Members, g \in 0..(MaxGen - 1) : RecvAppValid(m, s, g)
    \/ \E m \in Members, e \in 0..(MaxEpoch - 1), s \in Members, g \in 0..(MaxGen - 1) : RecvDelayedPastEpoch(m, e, s, g)
    \/ \E m \in Members, s \in Members, g \in 0..(MaxGen - 1) : RecvNonzeroPadding(m, s, g)
    \/ \E m \in Members, s \in Members, g \in 0..(MaxGen - 1) : RecvReplayRejected(m, s, g)
    \/ \E m \in Members : QueueProposal(m)
    \/ \E m \in Members : IssueSelfRemove(m)
    \/ \E m \in Members : ClearPending(m)
    \/ \E m \in Members : \E c \in CandidateTrees(epoch[m] + 1), r \in BOOLEAN : StagePublicCommit(m, c, r)
    \/ \E m \in Members : \E c \in CandidateTrees(epoch[m] + 1), r \in BOOLEAN : StagePrivateCommit(m, c, r)
    \/ \E e \in 1..MaxEpoch : \E c \in CandidateTrees(e) : DsFinalize(e, c)
    \/ \E m \in Members : MergeStagedCommit(m)
    \/ \E m \in Members : RejectStaleStaged(m)

Spec == Init /\ [][Next]_vars

(* ========================= Safety Invariants ========================= *)

TypeOK ==
    /\ \A m \in Members : epoch[m] \in 0..MaxEpoch
    /\ \A m \in Members : revision[m] >= 0
    /\ \A m \in Members : sentAppGen[m] \in 0..MaxGen
    /\ \A m \in Members : suspended[m] \in BOOLEAN
    /\ \A m \in Members : selfRemoveIssued[m] \in BOOLEAN
    /\ \A m \in Members : selfRemoveCount[m] \in 0..2

OwnRatchetNoSkipped ==
    \A m \in Members : skippedKeys[m][m] = {}

SkippedDisjointConsumed ==
    \A m \in Members, s \in Members :
        /\ skippedKeys[m][s] \cap recvConsumed[m][s] = {}
        /\ \A k \in skippedKeys[m][s] : k < recvHighGen[m][s]
        /\ Cardinality(skippedKeys[m][s]) <= MaxSkipped

(* Consumed generations NEVER exceed what was actually sent when in the same epoch *)
ConsumedBoundedBySent ==
    \A m \in Members, s \in Members :
        (epoch[m] = epoch[s] /\ treeId[m] = treeId[s]) =>
            \A g \in recvConsumed[m][s] : g < sentAppGen[s]

(* Validate-first zero-burn invariant: EVERY consumed generation was genuinely delivered (F-06) *)
ConsumedEqualsDelivered ==
    \A m \in Members, s \in Members :
        recvConsumed[m][s] = deliveredApp[m][s]

SelfRemoveEpochBound ==
    \A m \in Members :
        selfRemoveIssued[m] => selfRemoveEpoch[m] = epoch[m]

(* Ghost counter proves at most ONE SelfRemove can ever be issued per epoch! *)
SelfRemoveAtMostOncePerEpoch ==
    \A m \in Members : selfRemoveCount[m] <= 1

(* If a member's SelfRemove was issued at epoch e, pendingCount=0 MUST NOT erase the guard *)
SelfRemoveSurvivesClear ==
    \A m \in Members :
        (selfRemoveEpoch[m] = epoch[m]) => selfRemoveIssued[m] = TRUE

ForkConvergence ==
    \A m1, m2 \in Members :
        epoch[m1] = epoch[m2] => treeId[m1] = treeId[m2]

(* Action properties (verified across EVERY single state transition!) *)
EpochMonotonic ==
    [][\A m \in Members : epoch'[m] >= epoch[m]]_vars

RevisionMonotonic ==
    [][\A m \in Members : revision'[m] >= revision[m]]_vars

PastConsumedMonotonic ==
    [][\A m \in Members, e \in 0..MaxEpoch, s \in Members :
        (e < epoch[m]) => (pastConsumed[m][e][s] \subseteq pastConsumed'[m][e][s])]_vars

SuspendedNoActiveOps ==
    [][\A m \in Members :
        suspended[m] =>
            (epoch'[m] = epoch[m] /\ sentAppGen'[m] = sentAppGen[m] /\ pendingCount'[m] = pendingCount[m])]_vars

StateConstraint ==
    \A m \in Members : revision[m] <= MaxRev

=============================================================================
