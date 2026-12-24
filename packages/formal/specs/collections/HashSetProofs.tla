---------------------------- MODULE HashSetProofs ----------------------------
EXTENDS HashSet, FiniteSetTheorems, TLAPS

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY FS_EmptySet DEF Init, Inv, TypeOK, Finite
<1>2. TypeOK /\ [Next]_sets => TypeOK'
  BY DEF TypeOK, Next, Put
<1>3. TypeOK => Finite
  BY MembersFinite, FS_Subset DEF TypeOK, Finite
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec, Inv

THEOREM Isolation == Spec => [][Isolated]_sets
<1>1. TypeOK /\ [Next]_sets => [Isolated]_sets
  BY DEF TypeOK, Next, Put, Isolated
<1> QED BY <1>1, Inductive, PTL DEF Spec, Inv

(* The laws that HashSetLaws.tla.ts checks on the real source, for sets of any size. *)
THEOREM Algebra ==
  ASSUME NEW a, NEW b, NEW c
  PROVE  /\ a \cup b = b \cup a
         /\ a \cap b = b \cap a
         /\ a \cup (b \cap c) = (a \cup b) \cap (a \cup c)
         /\ a \cap (b \cup c) = (a \cap b) \cup (a \cap c)
         /\ a \ (b \cup c) = (a \ b) \cap (a \ c)
         /\ (a \cap b) \cup (a \ b) = a
         /\ (a \subseteq b) <=> (a \cap b = a)
         /\ (a \subseteq b) <=> (a \ b = {})
         /\ (a \subseteq b /\ b \subseteq a) <=> a = b
OBVIOUS

THEOREM UnionSize ==
  ASSUME NEW a \in SUBSET Members, NEW b \in SUBSET Members
  PROVE  Cardinality(a \cup b) = Cardinality(a) + Cardinality(b) - Cardinality(a \cap b)
BY MembersFinite, FS_Subset, FS_Union
=============================================================================
