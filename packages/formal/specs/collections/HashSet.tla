------------------------------- MODULE HashSet -------------------------------
(***************************************************************************)
(* effect/HashSet.  Each version is persistent: an operation puts its      *)
(* result in a slot and leaves every other version as it is.               *)
(***************************************************************************)
EXTENDS FiniteSets

CONSTANTS Versions, Members

ASSUME MembersFinite == IsFiniteSet(Members)

VARIABLE sets

Init == sets = [version \in Versions |-> {}]

Put(result, members) == sets' = [sets EXCEPT ![result] = members]

Next ==
  \E self, that, result \in Versions :
    \/ \E member \in Members :
         \/ Put(result, sets[self] \cup {member})
         \/ Put(result, sets[self] \ {member})
    \/ Put(result, sets[self] \cup sets[that])
    \/ Put(result, sets[self] \cap sets[that])
    \/ Put(result, sets[self] \ sets[that])

Spec == Init /\ [][Next]_sets

TypeOK == sets \in [Versions -> SUBSET Members]

Finite == \A version \in Versions : IsFiniteSet(sets[version])

Inv == TypeOK /\ Finite

Isolated == \A self, that \in Versions : sets'[self] # sets[self] /\ sets'[that] # sets[that] => self = that
=============================================================================
