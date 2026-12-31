------------------------- MODULE RmlsGroupMutant -------------------------
(*
  Negative mutation test #1: injects a NonzeroPadding ratchet-burn bug directly
  into the real `recvConsumed` state (no dummy boolean!), violating `ConsumedBoundedBySent`
  and `SkippedDisjointConsumed`!
*)
EXTENDS RmlsGroup

MutatedRecvNonzeroPadding(m, s, g) ==
    /\ suspended[m] = FALSE
    /\ s # m
    /\ g \in 0..(MaxGen - 1)
    /\ recvConsumed' = [recvConsumed EXCEPT ![m][s] = @ \cup {g}]
    /\ UNCHANGED <<epoch, revision, treeId, suspended, sentAppGen, recvHighGen,
                   skippedKeys, pastConsumed, pendingCount, selfRemoveIssued,
                   selfRemoveEpoch, selfRemoveCount, stagedBaseEpoch, stagedBaseTree,
                   stagedNextTree, stagedIsReinit, winningTree>>

MutantNext ==
    \/ Next
    \/ \E m \in Members, s \in Members, g \in 0..(MaxGen - 1) : MutatedRecvNonzeroPadding(m, s, g)

MutantSpec == Init /\ [][MutantNext]_vars
=============================================================================
