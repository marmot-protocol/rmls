------------------ MODULE RmlsMultiGroupSnapshotMutant ------------------
(*
  Negative mutation test (F-21): omits the `procRev[p] = storeRev` anti-rollback CAS
  guard during `CommitPersistCAS`, proving TLC catches stale-process nonce reuse across
  multi-step stage -> persist -> publish crash windows!
*)
EXTENDS RmlsMultiGroupSnapshot

MutatedPersistWithoutCAS(p) ==
    /\ procLoaded[p] = TRUE
    /\ stagedSendGen[p] # -1
    /\ procRev[p] < MaxRev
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

MutantNext ==
    \/ Next
    \/ \E p \in Procs : MutatedPersistWithoutCAS(p)

MutantSpec == Init /\ [][MutantNext]_vars
=============================================================================
