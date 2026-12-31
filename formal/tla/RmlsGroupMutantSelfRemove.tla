-------------------- MODULE RmlsGroupMutantSelfRemove --------------------
(*
  Negative mutation test #2 (F-06): injects a REALISTIC SelfRemove epoch-guard bug
  matching Rust's `Option<(Vec<u8>, u32)>`, where `ClearPending` clears BOTH
  `selfRemoveIssued` AND `selfRemoveEpoch`, allowing a second `IssueSelfRemove`
  in the same epoch and violating `SelfRemoveAtMostOncePerEpoch`!
*)
EXTENDS RmlsGroup

MutatedClearPending(m) ==
    /\ suspended[m] = FALSE
    /\ pendingCount[m] > 0
    /\ pendingCount' = [pendingCount EXCEPT ![m] = 0]
    /\ selfRemoveIssued' = [selfRemoveIssued EXCEPT ![m] = FALSE]
    /\ selfRemoveEpoch' = [selfRemoveEpoch EXCEPT ![m] = -1]
    /\ revision' = [revision EXCEPT ![m] = @ + 1]
    /\ UNCHANGED <<epoch, treeId, suspended, sentAppGen, recvHighGen, recvConsumed,
                   deliveredApp, skippedKeys, pastConsumed, selfRemoveCount,
                   stagedBaseEpoch, stagedBaseTree, stagedNextTree, stagedIsReinit, winningTree>>

MutantNext ==
    \/ Next
    \/ \E m \in Members : MutatedClearPending(m)

MutantSpec == Init /\ [][MutantNext]_vars
=============================================================================
