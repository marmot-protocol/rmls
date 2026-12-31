--------------------- MODULE RmlsMultiGroupSnapshot ---------------------
(*
  Generic MLS host-application persistence & multi-group contract model:
  1. Multi-process Snapshot v2 crash-recovery using atomic persist-before-publish CAS
     guarded by `(storeEpoch, storeRev)` (`min_epoch`, `min_revision`), including
     ExternalCommit resync preserving monotonic `min_revision` via `ExternalCommitOptions::initial_revision`.
  2. Multi-group `ReInit` / `Branch` requiring verified Resumption PSK (`hasResumptionPsk = TRUE`,
     matching `rmls::Group::join_reinit_from_welcome` / `join_branch_from_welcome`).
  3. Host-storage assumption: single-use vs `LastResort` KeyPackage consumption tracking is
     enforced by the host application's atomic storage CAS (not inside stateless `rmls`).
*)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS
    Procs,       \* e.g. {0, 1} (two concurrent processes sharing snapshot storage)
    Groups,      \* e.g. {0, 1} (predecessor & successor group)
    KeyPkgs,     \* e.g. {0, 1} (0 = single-use, 1 = LastResort)
    MaxRev       \* e.g. 4

VARIABLES
    (* Multi-process crash-recovery & Snapshot CAS variables *)
    storeEpoch,      \* Nat: persisted snapshot epoch
    storeRev,        \* Nat: persisted snapshot revision
    storeGen,        \* Nat: persisted outbound send generation
    procLoaded,      \* [Procs -> BOOLEAN]
    procEpoch,       \* [Procs -> 0..MaxRev]
    procRev,         \* [Procs -> 0..MaxRev]
    procGen,         \* [Procs -> 0..MaxRev]
    usedGens,        \* SUBSET (0..MaxRev): every outbound generation ever emitted on wire
    nonceReused,     \* BOOLEAN: MUST ALWAYS STAY FALSE!

    (* Multi-group ReInit/Branch + Resumption PSK + host KP lifecycle variables *)
    groupState,      \* [Groups -> {"uninit", "active", "suspended"}]
    successorHasPsk, \* BOOLEAN: whether successor group 1 verified predecessor Resumption PSK
    kpLastResort,    \* [KeyPkgs -> BOOLEAN]
    kpConsumedBy     \* [KeyPkgs -> SUBSET Groups]

vars == <<storeEpoch, storeRev, storeGen, procLoaded, procEpoch, procRev, procGen, usedGens,
          nonceReused, groupState, successorHasPsk, kpLastResort, kpConsumedBy>>

Init ==
    /\ storeEpoch = 0
    /\ storeRev = 0
    /\ storeGen = 0
    /\ procLoaded = [p \in Procs |-> FALSE]
    /\ procEpoch = [p \in Procs |-> 0]
    /\ procRev = [p \in Procs |-> 0]
    /\ procGen = [p \in Procs |-> 0]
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
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, usedGens, nonceReused,
                   groupState, successorHasPsk, kpLastResort, kpConsumedBy>>

(* Process sends an application message ONLY IF it commits snapshot CAS
   `(procEpoch[p], procRev[p]) = (storeEpoch, storeRev)` BEFORE transmitting on wire! *)
SendAndPersistCAS(p) ==
    /\ procLoaded[p] = TRUE
    /\ procRev[p] < MaxRev
    /\ procEpoch[p] = storeEpoch
    /\ procRev[p] = storeRev \* anti-rollback CAS guard!
    /\ LET g == procGen[p]
       IN  /\ storeRev' = procRev[p] + 1
           /\ storeGen' = g + 1
           /\ procRev' = [procRev EXCEPT ![p] = @ + 1]
           /\ procGen' = [procGen EXCEPT ![p] = g + 1]
           /\ nonceReused' = (nonceReused \/ (g \in usedGens))
           /\ usedGens' = usedGens \cup {g}
    /\ UNCHANGED <<storeEpoch, procLoaded, procEpoch, groupState, successorHasPsk,
                   kpLastResort, kpConsumedBy>>

(* ExternalCommit resync advances epoch AND preserves monotonic `storeRev + 1` floor! *)
ResyncExternalCommit(p) ==
    /\ procLoaded[p] = TRUE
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
    /\ usedGens' = {}
    /\ UNCHANGED <<procLoaded, nonceReused, groupState, successorHasPsk, kpLastResort, kpConsumedBy>>

(* Stale process CAS fails cleanly (must reload snapshot, emits nothing!) *)
StaleCasRejected(p) ==
    /\ procLoaded[p] = TRUE
    /\ (procRev[p] < storeRev \/ procEpoch[p] < storeEpoch)
    /\ procLoaded' = [procLoaded EXCEPT ![p] = FALSE]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procEpoch, procRev, procGen, usedGens,
                   nonceReused, groupState, successorHasPsk, kpLastResort, kpConsumedBy>>

(* Process crashes at any moment without corrupting persisted storage *)
ProcessCrash(p) ==
    /\ procLoaded[p] = TRUE
    /\ procLoaded' = [procLoaded EXCEPT ![p] = FALSE]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procEpoch, procRev, procGen, usedGens,
                   nonceReused, groupState, successorHasPsk, kpLastResort, kpConsumedBy>>

(* Suspend group 0 via ReInit *)
SuspendForReInit ==
    /\ groupState[0] = "active"
    /\ groupState' = [groupState EXCEPT ![0] = "suspended"]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procLoaded, procEpoch, procRev, procGen,
                   usedGens, nonceReused, successorHasPsk, kpLastResort, kpConsumedBy>>

(* Create successor group 1 via ReInit/Branch: REQUIRES verified predecessor Resumption PSK! *)
CreateSuccessorGroup(kp, hasPsk) ==
    /\ groupState[1] = "uninit"
    /\ groupState[0] \in {"active", "suspended"}
    /\ hasPsk = TRUE \* RFC 9420 §11.2 / §11.3 Resumption PSK mandatory!
    /\ (kpLastResort[kp] = FALSE => kpConsumedBy[kp] = {})
    /\ groupState' = [groupState EXCEPT ![1] = "active"]
    /\ successorHasPsk' = TRUE
    /\ kpConsumedBy' = [kpConsumedBy EXCEPT ![kp] = @ \cup {1}]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procLoaded, procEpoch, procRev, procGen,
                   usedGens, nonceReused, kpLastResort>>

(* Host storage enforces single-use KP consumption at most once across all groups *)
ConsumeKeyPackageInGroup0(kp) ==
    /\ groupState[0] = "active"
    /\ 0 \notin kpConsumedBy[kp]
    /\ (kpLastResort[kp] = FALSE => kpConsumedBy[kp] = {})
    /\ kpConsumedBy' = [kpConsumedBy EXCEPT ![kp] = @ \cup {0}]
    /\ UNCHANGED <<storeEpoch, storeRev, storeGen, procLoaded, procEpoch, procRev, procGen,
                   usedGens, nonceReused, groupState, successorHasPsk, kpLastResort>>

Next ==
    \/ \E p \in Procs : LoadSnapshot(p)
    \/ \E p \in Procs : SendAndPersistCAS(p)
    \/ \E p \in Procs : ResyncExternalCommit(p)
    \/ \E p \in Procs : StaleCasRejected(p)
    \/ \E p \in Procs : ProcessCrash(p)
    \/ SuspendForReInit
    \/ \E k \in KeyPkgs, hp \in BOOLEAN : CreateSuccessorGroup(k, hp)
    \/ \E k \in KeyPkgs : ConsumeKeyPackageInGroup0(k)

Spec == Init /\ [][Next]_vars

(* ========================= Safety Invariants ========================= *)

(* Multi-process crash/race NEVER causes outbound generation / nonce reuse! *)
NoNonceReuseAcrossCrash ==
    nonceReused = FALSE

(* Active successor group MUST have verified predecessor Resumption PSK *)
SuccessorRequiresResumptionPsk ==
    (groupState[1] = "active") => successorHasPsk = TRUE

(* Single-use KeyPackage is NEVER consumed by more than one group *)
SingleUseKpAtMostOnce ==
    \A k \in KeyPkgs :
        (kpLastResort[k] = FALSE) => Cardinality(kpConsumedBy[k]) <= 1

(* Persisted (epoch, revision) is strictly monotonic across crashes, races, & ExternalCommit resync *)
PersistedRevMonotonic ==
    [][storeEpoch' >= storeEpoch /\ storeRev' >= storeRev]_vars

=============================================================================
