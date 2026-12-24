----------------------------- MODULE DrainProofs -----------------------------
EXTENDS Drain, Naturals, NaturalsInduction, FiniteSetTheorems, TLAPS

THEOREM Safety == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  BY DEF TypeOK, Next, Start, RemoveFirst, vars
<1> QED BY <1>1, <1>2, PTL DEF Spec

AtMost(n) == running /\ IsFiniteSet(left) /\ Cardinality(left) <= n

THEOREM Progress == Spec => Drains
<1> DEFINE P(n) == Spec => (AtMost(n) ~> left = {})
<1>1. P(0)
  <2>1. AtMost(0) => left = {}
    BY FS_EmptySet, FS_CardinalityType DEF AtMost
  <2> QED BY <2>1, PTL
<1>2. ASSUME NEW n, n \in Nat PROVE P(n) => P(n + 1)
  <2>1. AtMost(n + 1) /\ [Next]_vars => AtMost(n + 1)'
    BY <1>2, FS_RemoveElement, FS_CardinalityType DEF AtMost, Next, Start, RemoveFirst, vars
  <2>2. AtMost(n + 1) /\ <<RemoveFirst>>_vars => AtMost(n)'
    BY <1>2, FS_RemoveElement, FS_CardinalityType DEF AtMost, RemoveFirst, vars
  <2>3. AtMost(n + 1) => left = {} \/ ENABLED <<RemoveFirst>>_vars
    <3>1. ASSUME NEW entry \in left PROVE ENABLED <<RemoveFirst>>_vars
      BY <3>1, ExpandENABLED DEF RemoveFirst, vars
    <3> QED BY <3>1
  <2>4. Spec => (AtMost(n + 1) ~> AtMost(n) \/ left = {})
    BY <2>1, <2>2, <2>3, PTL DEF Spec
  <2> QED BY <2>4, PTL
<1>3. \A n \in Nat : P(n)
  <2> HIDE DEF P
  <2> QED BY <1>1, <1>2, NatInduction, Isa
<1>4. PICK n : n \in Nat /\ n = Cardinality(Entries)
  BY EntriesFinite, FS_CardinalityType
<1>5. TypeOK /\ running => AtMost(n)
  BY <1>4, EntriesFinite, FS_Subset DEF TypeOK, AtMost
<1>6. Spec => (AtMost(n) ~> left = {})
  BY <1>3, <1>4
<1> QED BY <1>5, <1>6, Safety, PTL DEF Drains
=============================================================================
