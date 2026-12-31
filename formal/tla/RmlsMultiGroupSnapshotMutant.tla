------------------ MODULE RmlsMultiGroupSnapshotMutant ------------------
(*
  Negative mutation test: omits the `procRev[p] = storeRev` anti-rollback CAS guard,
  proving TLC catches stale-process nonce/generation reuse!
*)
EXTENDS RmlsMultiGroupSnapshot

MutatedSendWithoutCAS(p) ==
    /\ procLoaded[p] = TRUE
    /\ procRev[p] < MaxRev
    /\ LET g == procGen[p]
       IN  /\ storeRev' = procRev[p] + 1
           /\ storeGen' = g + 1
           /\ procRev' = [procRev EXCEPT ![p] = @ + 1]
           /\ procGen' = [procGen EXCEPT ![p] = g + 1]
           /\ nonceReused' = (nonceReused \/ (g \in usedGens))
           /\ usedGens' = usedGens \cup {g}
    /\ UNCHANGED <<storeEpoch, procLoaded, procEpoch, groupState, successorHasPsk,
                   kpLastResort, kpConsumedBy>>

MutantNext ==
    \/ Next
    \/ \E p \in Procs : MutatedSendWithoutCAS(p)

MutantSpec == Init /\ [][MutantNext]_vars
=============================================================================
