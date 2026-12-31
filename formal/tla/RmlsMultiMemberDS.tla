------------------------ MODULE RmlsMultiMemberDS ------------------------
(*
  Generic RFC 9420 multi-member MLS model over an asynchronous Delivery Service (DS)
  with:
    - Multi-staged commits per member (`stagedPool`, up to 2 concurrent staged commits)
    - Competing member Commits AND racing ExternalCommits (including LOSING ExternalCommits!)
    - Member removal/rejoin & terminal eviction
    - Strict two-phase StageCommit / MergeStagedCommit base-state binding
*)
EXTENDS Integers, FiniteSets

CONSTANTS
    Members,     \* e.g. {0, 1, 2}
    MaxEpoch     \* e.g. 2

VARIABLES
    epoch,          \* [Members -> 0..MaxEpoch]
    treeId,         \* [Members -> Nat]
    active,         \* [Members -> BOOLEAN] (whether member is currently in group)
    stagedPool,     \* [Members -> SUBSET [baseEp, baseTree, nextTree, removed]] (max 2)
    extPending,     \* [Members -> BOOLEAN] (outsider created an ExternalCommit awaiting DS)
    extBaseEp,      \* [Members -> 0..MaxEpoch]
    extNextTree,    \* [Members -> Nat]
    dsAccepted,     \* [0..MaxEpoch -> BOOLEAN]
    dsTree,         \* [0..MaxEpoch -> Nat]
    dsRoster,       \* [0..MaxEpoch -> SUBSET Members]
    nextTreeSeq     \* Nat: fresh unique treeId generator

vars == <<epoch, treeId, active, stagedPool, extPending, extBaseEp, extNextTree,
          dsAccepted, dsTree, dsRoster, nextTreeSeq>>

Init ==
    /\ epoch = [m \in Members |-> 0]
    /\ treeId = [m \in Members |-> 1]
    /\ active = [m \in Members |-> (m \in {0, 1})] \* Member 2 starts outside (can ExternalCommit!)
    /\ stagedPool = [m \in Members |-> {}]
    /\ extPending = [m \in Members |-> FALSE]
    /\ extBaseEp = [m \in Members |-> 0]
    /\ extNextTree = [m \in Members |-> 0]
    /\ dsAccepted = [e \in 0..MaxEpoch |-> (e = 0)]
    /\ dsTree = [e \in 0..MaxEpoch |-> IF e = 0 THEN 1 ELSE 0]
    /\ dsRoster = [e \in 0..MaxEpoch |-> IF e = 0 THEN {0, 1} ELSE {}]
    /\ nextTreeSeq = 2

(* An active member stages a local candidate commit (may hold up to 2 staged commits!) *)
StageLocalCommit(m, victim) ==
    /\ active[m] = TRUE
    /\ epoch[m] < MaxEpoch
    /\ Cardinality(stagedPool[m]) < 2
    /\ victim \in Members \cup {-1}
    /\ (victim # -1) => (victim # m /\ active[victim] = TRUE)
    /\ LET rec == [baseEp |-> epoch[m],
                   baseTree |-> treeId[m],
                   nextTree |-> nextTreeSeq,
                   removed |-> IF victim = -1 THEN {} ELSE {victim}]
       IN  stagedPool' = [stagedPool EXCEPT ![m] = @ \cup {rec}]
    /\ nextTreeSeq' = nextTreeSeq + 1
    /\ UNCHANGED <<epoch, treeId, active, extPending, extBaseEp, extNextTree,
                   dsAccepted, dsTree, dsRoster>>

(* DS accepts one of member m's staged commits as the canonical commit for epoch+1 *)
DsAcceptMemberCommit(m) ==
    \E c \in stagedPool[m] :
        /\ LET baseE == c.baseEp
               nextE == baseE + 1
           IN  /\ nextE <= MaxEpoch
               /\ dsAccepted[baseE] = TRUE
               /\ dsTree[baseE] = c.baseTree
               /\ dsAccepted[nextE] = FALSE
               /\ m \in dsRoster[baseE]
               /\ dsAccepted' = [dsAccepted EXCEPT ![nextE] = TRUE]
               /\ dsTree' = [dsTree EXCEPT ![nextE] = c.nextTree]
               /\ dsRoster' = [dsRoster EXCEPT ![nextE] = dsRoster[baseE] \ c.removed]
        /\ UNCHANGED <<epoch, treeId, active, stagedPool, extPending, extBaseEp, extNextTree,
                       nextTreeSeq>>

(* Outsider prepares an ExternalCommit on baseE (may WIN or LOSE the race at DS!) *)
StageExternalCommit(joiner, baseE) ==
    /\ baseE \in 0..(MaxEpoch - 1)
    /\ dsAccepted[baseE] = TRUE
    /\ joiner \notin dsRoster[baseE]
    /\ active[joiner] = FALSE
    /\ extPending[joiner] = FALSE
    /\ extPending' = [extPending EXCEPT ![joiner] = TRUE]
    /\ extBaseEp' = [extBaseEp EXCEPT ![joiner] = baseE]
    /\ extNextTree' = [extNextTree EXCEPT ![joiner] = nextTreeSeq]
    /\ nextTreeSeq' = nextTreeSeq + 1
    /\ UNCHANGED <<epoch, treeId, active, stagedPool, dsAccepted, dsTree, dsRoster>>

(* DS accepts joiner's pending ExternalCommit (WINNING ExternalCommit) *)
DsAcceptExternalCommit(joiner) ==
    /\ extPending[joiner] = TRUE
    /\ LET baseE == extBaseEp[joiner]
           nextE == baseE + 1
       IN  /\ dsAccepted[baseE] = TRUE
           /\ dsAccepted[nextE] = FALSE
           /\ joiner \notin dsRoster[baseE]
           /\ dsAccepted' = [dsAccepted EXCEPT ![nextE] = TRUE]
           /\ dsTree' = [dsTree EXCEPT ![nextE] = extNextTree[joiner]]
           /\ dsRoster' = [dsRoster EXCEPT ![nextE] = dsRoster[baseE] \cup {joiner}]
           /\ epoch' = [epoch EXCEPT ![joiner] = nextE]
           /\ treeId' = [treeId EXCEPT ![joiner] = extNextTree[joiner]]
           /\ active' = [active EXCEPT ![joiner] = TRUE]
           /\ extPending' = [extPending EXCEPT ![joiner] = FALSE]
    /\ UNCHANGED <<stagedPool, extBaseEp, extNextTree, nextTreeSeq>>

(* DS rejects a LOSING ExternalCommit because another commit already finalized baseE + 1 *)
RejectLosingExternalCommit(joiner) ==
    /\ extPending[joiner] = TRUE
    /\ dsAccepted[extBaseEp[joiner] + 1] = TRUE
    /\ extPending' = [extPending EXCEPT ![joiner] = FALSE]
    /\ UNCHANGED <<epoch, treeId, active, stagedPool, extBaseEp, extNextTree,
                   dsAccepted, dsTree, dsRoster, nextTreeSeq>>

(* Member merges a staged commit from stagedPool[m] ONLY IF base state matches AND DS accepted it *)
MergeOwnAcceptedCommit(m) ==
    /\ active[m] = TRUE
    /\ \E c \in stagedPool[m] :
        /\ c.baseEp = epoch[m]
        /\ c.baseTree = treeId[m]
        /\ LET nextE == epoch[m] + 1
           IN  /\ nextE <= MaxEpoch
               /\ dsAccepted[nextE] = TRUE
               /\ dsTree[nextE] = c.nextTree
               /\ epoch' = [epoch EXCEPT ![m] = nextE]
               /\ treeId' = [treeId EXCEPT ![m] = dsTree[nextE]]
               /\ active' = [active EXCEPT ![m] = (m \in dsRoster[nextE])]
               /\ stagedPool' = [stagedPool EXCEPT ![m] = @ \ {c}]
    /\ UNCHANGED <<extPending, extBaseEp, extNextTree, dsAccepted, dsTree, dsRoster, nextTreeSeq>>

(* Member receives and adopts DS's canonical commit for epoch[m] + 1 (leaving old staged commits stale!) *)
ReceiveDsCommit(m) ==
    /\ active[m] = TRUE
    /\ epoch[m] < MaxEpoch
    /\ LET nextE == epoch[m] + 1
       IN  /\ dsAccepted[nextE] = TRUE
           /\ epoch' = [epoch EXCEPT ![m] = nextE]
           /\ treeId' = [treeId EXCEPT ![m] = dsTree[nextE]]
           /\ active' = [active EXCEPT ![m] = (m \in dsRoster[nextE])]
    /\ UNCHANGED <<stagedPool, extPending, extBaseEp, extNextTree,
                   dsAccepted, dsTree, dsRoster, nextTreeSeq>>

(* Member rejects & discards any STALE staged commit whose base state no longer matches `self` *)
RejectStaleStagedMerge(m) ==
    \E c \in stagedPool[m] :
        /\ (c.baseEp # epoch[m] \/ c.baseTree # treeId[m])
        /\ stagedPool' = [stagedPool EXCEPT ![m] = @ \ {c}]
        /\ UNCHANGED <<epoch, treeId, active, extPending, extBaseEp, extNextTree,
                       dsAccepted, dsTree, dsRoster, nextTreeSeq>>

Next ==
    \/ \E m \in Members, v \in Members \cup {-1} : StageLocalCommit(m, v)
    \/ \E m \in Members : DsAcceptMemberCommit(m)
    \/ \E j \in Members, e \in 0..(MaxEpoch - 1) : StageExternalCommit(j, e)
    \/ \E j \in Members : DsAcceptExternalCommit(j)
    \/ \E j \in Members : RejectLosingExternalCommit(j)
    \/ \E m \in Members : MergeOwnAcceptedCommit(m)
    \/ \E m \in Members : ReceiveDsCommit(m)
    \/ \E m \in Members : RejectStaleStagedMerge(m)
    \/ (\A m \in Members : (~active[m] \/ epoch[m] = MaxEpoch) /\ ~extPending[m]) /\ UNCHANGED vars

Spec == Init /\ [][Next]_vars

(* ========================= Safety Invariants ========================= *)

(* Any two active members at the same epoch ALWAYS hold the exact same canonical treeId *)
SingleWinningTreePerEpoch ==
    \A m1, m2 \in Members :
        (active[m1] /\ active[m2] /\ epoch[m1] = epoch[m2]) => treeId[m1] = treeId[m2]

(* Every active member at epoch e >= 1 matches DS's canonical tree and is in dsRoster[e] *)
ActiveMembersMatchDS ==
    \A m \in Members :
        (active[m] /\ epoch[m] >= 1) =>
            (dsAccepted[epoch[m]] /\ treeId[m] = dsTree[epoch[m]] /\ m \in dsRoster[epoch[m]])

(* Epoch is strictly monotonic for every member *)
EpochMonotonic ==
    [][\A m \in Members : epoch'[m] >= epoch[m]]_vars

StateConstraint ==
    nextTreeSeq <= 6

=============================================================================
