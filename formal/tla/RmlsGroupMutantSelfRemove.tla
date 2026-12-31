-------------------- MODULE RmlsGroupMutantSelfRemove --------------------
(*
  Negative mutation test #2: injects a real SelfRemove epoch-guard bug where
  `ClearPending` erroneously clears `selfRemoveIssued` while staying in the same epoch!
*)
EXTENDS RmlsGroup

MutatedClearPending(m) ==
    /\ suspended[m] = FALSE
    /\ pendingCount[m] > 0
    /\ pendingCount' = [pendingCount EXCEPT ![m] = 0]
    /\ selfRemoveIssued' = [selfRemoveIssued EXCEPT ![m] = FALSE]
    /\ revision' = [revision EXCEPT ![m] = @ + 1]
    /\ UNCHANGED <<epoch, treeId, suspended, sentAppGen, recvHighGen, recvConsumed,
                   skippedKeys, pastConsumed, selfRemoveEpoch, selfRemoveCount,
                   stagedBaseEpoch, stagedBaseTree, stagedNextTree, stagedIsReinit, winningTree>>

MutantNext ==
    \/ Next
    \/ \E m \in Members : MutatedClearPending(m)

MutantSpec == Init /\ [][MutantNext]_vars
=============================================================================
