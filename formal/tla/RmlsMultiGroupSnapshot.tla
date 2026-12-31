--------------------- MODULE RmlsMultiGroupSnapshot ---------------------
(*
  Generic MLS host-application persistence & multi-group contract model (F-21):
  Explicitly models TWO separate crash windows between local computation, atomic CAS
  persistence, and network publish:
    1. StageSend(p): process encrypts message & prepares next snapshot in RAM (crash here emits nothing).
    2. CommitPersistCAS(p): host commits `(procEpoch, procRev) = (storeEpoch, storeRev)` CAS
       before publishing (crash after CAS drops the packet cleanly without nonce reuse!).
    3. PublishWire(p): emits the CAS-persisted generation to `usedGens`.
    4. ResyncExternalCommit(p): advances `(storeEpoch, storeRev)` monotonically using
       `ExternalCommitOptions::initial_revision`.
    5. Multi-group ReInit/Branch + host-enforced single-use vs LastResort KeyPackage tracking.
  Clearly documents the split between `rmls` library invariants (revision monotonicity,
  Resumption PSK enforcement) and host-DB atomic CAS contracts (snapshot CAS + KP single-use).
*)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS
    Procs,       \* e.g. {0, 1}
    Groups,      \* e.g. {0, 1}
    KeyPkgs,     \* e.g. {0, 1} (0 = single-use, 1 = LastResort)
    MaxRev       \* e.g. 4

VARIABLES
    storeEpoch,          \* Nat: persisted snapshot epoch
    storeRev,            \* Nat: persisted snapshot revision
    storeGen,            \* Nat: persisted outbound send generation
    procLoaded,          \* [Procs -> BOOLEAN]
    procEpoch,           \* [Procs -> 0..MaxRev]
    procRev,             \* [Procs -> 0..MaxRev]
    procGen,             \* [Procs -> 0..MaxRev]
    stagedSendGen,       \* [Procs -> -1..MaxRev] (-1 = none staged in RAM)
    persistedOutboxGen,  \* [Procs -> -1..MaxRev] (-1 = none awaiting wire publish after CAS)
    persistedOutboxEp,   \* [Procs -> 0..MaxRev] epoch of persisted outbox packet
    usedGens,            \* SUBSET (0..MaxRev \X 0..MaxRev): <<epoch, gen>> pairs emitted on wire
    nonceReused,         \* BOOLEAN: MUST ALWAYS STAY FALSE!
    groupState,          \* [Groups -> {"uninit", "active", "suspended"}]
    successorHasPsk,     \* BOOLEAN: successor verified predecessor Resumption PSK
    kpLastResort,        \* [KeyPkgs -> BOOLEAN]
    kpConsumedBy         \* [KeyPkgs -> SUBSET Groups]

vars == <<storeEpoch, storeRev, storeGen, procLoaded, procEpoch, procRev, procGen,
          stagedSendGen, persistedOutboxGen, persistedOutboxEp, usedGens, nonceReused, groupState,
          successorHasPsk, kpLastResort, kpConsumedBy>>

Init ==
    /\ storeEpoch = 0
    /\ storeRev = 0
    /\ storeGen = 0
    /\ procLoaded = [p \in Procs |-> FALSE]
    /\ procEpoch = [p \in Procs |-> 0]
    /\ procRev = [p \in Procs |-> 0]
    /\ procGen = [p \in Procs |-> 0]
    /\ stagedSendGen = [p \in Procs |-> -1]
    /\ persistedOutboxGen = [p \in Procs |-> -1]
    /\ persistedOutboxEp = [p \in Procs |-> 0]
    /\ usedGens = {}
    /\ nonceReused = FALSE
    /\ groupState = (0 :> "active" @@ 1 :> "uninit")
    /\ successorHasPsk = FALSE
    /\ kpLastResort = (0 :> FALSE @@ 1 :> TRUE)
    /\ kpConsumedBy = [k \in KeyPkgs |-> {}]

(* Process restores latest snapshot from storage *)
LoadSnapshot(p) ==
    /\ procLoaded[p] = FALSE
    /\ procLoaded' = [procLoaded EXCEPT ![p] = TRUE]
    /\ procEpoch' = [procEpoch EXCEPT ![p] = storeEpoch]
    /\ procRev' = [procRev EXCEPT ![p] = storeRev]
    /\ procGen' = [procGen EXCEPT ![p] = storeGen]
    /\ stagedSendGen' = [stagedSendGen EXCEPT ![p] = -1]
    /\ persistedOutboxGen' = [persistedOutboxGen EXCEPT ![p] = -1]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, persistedOutboxEp, usedGens, nonceReused,
                   groupState, successorHasPsk, kpLastResort, kpConsumedBy>>

(* Step 1: Process computes outbound ciphertext & next snapshot in memory (crash window #1!) *)
StageSend(p) ==
    /\ procLoaded[p] = TRUE
    /\ stagedSendGen[p] = -1
    /\ persistedOutboxGen[p] = -1
    /\ procRev[p] < MaxRev
    /\ stagedSendGen' = [stagedSendGen EXCEPT ![p] = procGen[p]]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procLoaded, procEpoch, procRev, procGen,
                   persistedOutboxGen, persistedOutboxEp, usedGens, nonceReused, groupState,
                   successorHasPsk, kpLastResort, kpConsumedBy>>

(* Step 2: Host commits snapshot CAS BEFORE wire publish (crash window #2 after CAS!) *)
CommitPersistCAS(p) ==
    /\ procLoaded[p] = TRUE
    /\ stagedSendGen[p] # -1
    /\ procEpoch[p] = storeEpoch
    /\ procRev[p] = storeRev \* host-DB anti-rollback CAS guard!
    /\ LET g == stagedSendGen[p]
       IN  /\ storeRev' = procRev[p] + 1
           /\ storeGen' = g + 1
           /\ procRev' = [procRev EXCEPT ![p] = @ + 1]
           /\ procGen' = [procGen EXCEPT ![p] = g + 1]
           /\ stagedSendGen' = [stagedSendGen EXCEPT ![p] = -1]
           /\ persistedOutboxGen' = [persistedOutboxGen EXCEPT ![p] = g]
           /\ persistedOutboxEp' = [persistedOutboxEp EXCEPT ![p] = procEpoch[p]]
    /\ UNCHANGED <<storeEpoch, procLoaded, procEpoch, usedGens, nonceReused, groupState,
                   successorHasPsk, kpLastResort, kpConsumedBy>>

(* Step 3: Publish CAS-persisted ciphertext onto the wire (keyed by <<epoch, gen>>) *)
PublishWire(p) ==
    /\ procLoaded[p] = TRUE
    /\ persistedOutboxGen[p] # -1
    /\ LET keyPair == <<persistedOutboxEp[p], persistedOutboxGen[p]>>
       IN  /\ nonceReused' = (nonceReused \/ (keyPair \in usedGens))
           /\ usedGens' = usedGens \cup {keyPair}
           /\ persistedOutboxGen' = [persistedOutboxGen EXCEPT ![p] = -1]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procLoaded, procEpoch, procRev, procGen,
                   stagedSendGen, persistedOutboxEp, groupState, successorHasPsk, kpLastResort,
                   kpConsumedBy>>

(* ExternalCommit resync advances epoch AND preserves monotonic `storeRev + 1` floor! *)
ResyncExternalCommit(p) ==
    /\ procLoaded[p] = TRUE
    /\ stagedSendGen[p] = -1
    /\ persistedOutboxGen[p] = -1
    /\ procEpoch[p] < MaxRev
    /\ procRev[p] < MaxRev
    /\ procEpoch[p] = storeEpoch
    /\ procRev[p] = storeRev
    /\ storeEpoch' = storeEpoch + 1
    /\ storeRev' = storeRev + 1
    /\ storeGen' = 0
    /\ procEpoch' = [procEpoch EXCEPT ![p] = storeEpoch + 1]
    /\ procRev' = [procRev EXCEPT ![p] = storeRev + 1]
    /\ procGen' = [procGen EXCEPT ![p] = 0]
    /\ UNCHANGED <<procLoaded, stagedSendGen, persistedOutboxGen, persistedOutboxEp, usedGens,
                   nonceReused, groupState, successorHasPsk, kpLastResort, kpConsumedBy>>

(* Stale process CAS fails cleanly (must reload snapshot, emits nothing!) *)
StaleCasRejected(p) ==
    /\ procLoaded[p] = TRUE
    /\ (procRev[p] < storeRev \/ procEpoch[p] < storeEpoch)
    /\ procLoaded' = [procLoaded EXCEPT ![p] = FALSE]
    /\ stagedSendGen' = [stagedSendGen EXCEPT ![p] = -1]
    /\ persistedOutboxGen' = [persistedOutboxGen EXCEPT ![p] = -1]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procEpoch, procRev, procGen, persistedOutboxEp,
                   usedGens, nonceReused, groupState, successorHasPsk, kpLastResort, kpConsumedBy>>

(* Process crashes at ANY step (before CAS, after CAS before PublishWire, or idle) *)
ProcessCrash(p) ==
    /\ procLoaded[p] = TRUE
    /\ procLoaded' = [procLoaded EXCEPT ![p] = FALSE]
    /\ stagedSendGen' = [stagedSendGen EXCEPT ![p] = -1]
    /\ persistedOutboxGen' = [persistedOutboxGen EXCEPT ![p] = -1]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procEpoch, procRev, procGen, persistedOutboxEp,
                   usedGens, nonceReused, groupState, successorHasPsk, kpLastResort, kpConsumedBy>>

SuspendForReInit ==
    /\ groupState[0] = "active"
    /\ groupState' = [groupState EXCEPT ![0] = "suspended"]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procLoaded, procEpoch, procRev, procGen,
                   stagedSendGen, persistedOutboxGen, persistedOutboxEp, usedGens, nonceReused,
                   successorHasPsk, kpLastResort, kpConsumedBy>>

CreateSuccessorGroup(kp, hasPsk) ==
    /\ groupState[1] = "uninit"
    /\ groupState[0] \in {"active", "suspended"}
    /\ hasPsk = TRUE
    /\ (kpLastResort[kp] = FALSE => kpConsumedBy[kp] = {})
    /\ groupState' = [groupState EXCEPT ![1] = "active"]
    /\ successorHasPsk' = TRUE
    /\ kpConsumedBy' = [kpConsumedBy EXCEPT ![kp] = @ \cup {1}]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procLoaded, procEpoch, procRev, procGen,
                   stagedSendGen, persistedOutboxGen, persistedOutboxEp, usedGens, nonceReused,
                   kpLastResort>>

ConsumeKeyPackageInGroup0(kp) ==
    /\ groupState[0] = "active"
    /\ 0 \notin kpConsumedBy[kp]
    /\ (kpLastResort[kp] = FALSE => kpConsumedBy[kp] = {})
    /\ kpConsumedBy' = [kpConsumedBy EXCEPT ![kp] = @ \cup {0}]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procLoaded, procEpoch, procRev, procGen,
                   stagedSendGen, persistedOutboxGen, persistedOutboxEp, usedGens, nonceReused,
                   groupState, successorHasPsk, kpLastResort>>

Next ==
    \/ \E p \in Procs : LoadSnapshot(p)
    \/ \E p \in Procs : StageSend(p)
    \/ \E p \in Procs : CommitPersistCAS(p)
    \/ \E p \in Procs : PublishWire(p)
    \/ \E p \in Procs : ResyncExternalCommit(p)
    \/ \E p \in Procs : StaleCasRejected(p)
    \/ \E p \in Procs : ProcessCrash(p)
    \/ SuspendForReInit
    \/ \E k \in KeyPkgs, hp \in BOOLEAN : CreateSuccessorGroup(k, hp)
    \/ \E k \in KeyPkgs : ConsumeKeyPackageInGroup0(k)

Spec == Init /\ [][Next]_vars

(* ========================= Safety Invariants ========================= *)

NoNonceReuseAcrossCrash ==
    nonceReused = FALSE

SuccessorRequiresResumptionPsk ==
    (groupState[1] = "active") => successorHasPsk = TRUE

SingleUseKpAtMostOnce ==
    \A k \in KeyPkgs :
        (kpLastResort[k] = FALSE) => Cardinality(kpConsumedBy[k]) <= 1

PersistedRevMonotonic ==
    [][storeEpoch' >= storeEpoch /\ storeRev' >= storeRev]_vars

=============================================================================
