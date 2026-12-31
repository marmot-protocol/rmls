--------------------- MODULE RmlsMultiMemberDSMutant ---------------------
(*
  Negative mutation test: omits the base-epoch/tree binding check when merging
  a staged commit from `stagedPool[m]`, allowing a member that lost a race to
  merge its stale staged commit and fork the group!
*)
EXTENDS RmlsMultiMemberDS

MutatedStaleMerge(m) ==
    /\ active[m] = TRUE
    /\ \E c \in stagedPool[m] :
        /\ (c.baseEp # epoch[m] \/ c.baseTree # treeId[m])
        /\ epoch' = [epoch EXCEPT ![m] = c.baseEp + 1]
        /\ treeId' = [treeId EXCEPT ![m] = c.nextTree]
        /\ stagedPool' = [stagedPool EXCEPT ![m] = @ \ {c}]
    /\ UNCHANGED <<active, speculativeExt, extPending, extBaseEp, extNextTree,
                   dsAccepted, dsTree, dsRoster, nextTreeSeq>>

MutantNext ==
    \/ Next
    \/ \E m \in Members : MutatedStaleMerge(m)

MutantSpec == Init /\ [][MutantNext]_vars
=============================================================================
