------------------------- MODULE RmlsGroupMutant -------------------------
(*
  Negative mutation test #1 (F-06): injects a REALISTIC NonzeroPadding ratchet-burn
  bug where a genuinely sent message (`g < sentAppGen[s]`, same epoch/tree) fails
  padding validation AFTER burning `recvConsumed` without delivering (`deliveredApp`
  unchanged), violating `ConsumedEqualsDelivered`!
*)
EXTENDS RmlsGroup

MutatedRecvNonzeroPadding(m, s, g) ==
    /\ suspended[m] = FALSE
    /\ s # m
    /\ epoch[m] = epoch[s]
    /\ treeId[m] = treeId[s]
    /\ g \in 0..(MaxGen - 1)
    /\ g < sentAppGen[s]
    /\ g \notin recvConsumed[m][s]
    /\ recvConsumed' = [recvConsumed EXCEPT ![m][s] = @ \cup {g}]
    /\ UNCHANGED <<epoch, revision, treeId, suspended, sentAppGen, recvHighGen,
                   deliveredApp, skippedKeys, pastConsumed, pendingCount, selfRemoveIssued,
                   selfRemoveEpoch, selfRemoveCount, stagedBaseEpoch, stagedBaseTree,
                   stagedNextTree, stagedIsReinit, winningTree>>

MutantNext ==
    \/ Next
    \/ \E m \in Members, s \in Members, g \in 0..(MaxGen - 1) : MutatedRecvNonzeroPadding(m, s, g)

MutantSpec == Init /\ [][MutantNext]_vars
=============================================================================
