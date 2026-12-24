----------------------------- MODULE DrainProofs -----------------------------
EXTENDS Drain, Naturals, NaturalsInduction, FiniteSetTheorems, TLAPS

THEOREM Safety == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_left => TypeOK'
  BY FS_Subset DEF TypeOK, Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

AtMost(n) == IsFiniteSet(left) /\ Cardinality(left) <= n

THEOREM Termination == Spec => Ends
<1> DEFINE P(n) == Spec => (AtMost(n) ~> left = {})
<1>1. P(0)
  <2>1. AtMost(0) => left = {}
    BY FS_EmptySet, FS_CardinalityType DEF AtMost
  <2> QED BY <2>1, PTL
<1>2. ASSUME NEW n \in Nat PROVE P(n) => P(n + 1)
  <2>1. AtMost(n + 1) /\ [Next]_left => AtMost(n + 1)'
    BY FS_RemoveElement, FS_CardinalityType DEF AtMost, Next
  <2>2. AtMost(n + 1) /\ <<Next>>_left => AtMost(n)'
    BY FS_RemoveElement, FS_CardinalityType DEF AtMost, Next
  <2>3. AtMost(n + 1) => left = {} \/ ENABLED <<Next>>_left
    <3>1. ASSUME NEW entry \in left PROVE ENABLED <<Next>>_left
      BY <3>1, ExpandENABLED DEF Next
    <3> QED BY <3>1
  <2>4. Spec => (AtMost(n + 1) ~> AtMost(n) \/ left = {})
    BY <2>1, <2>2, <2>3, PTL DEF Spec
  <2> QED BY <2>4, PTL
<1>3. \A n \in Nat : P(n)
  <2> HIDE DEF P
  <2> QED BY <1>1, <1>2, NatInduction, Isa
<1>4. Spec => \E n \in Nat : AtMost(n)
  <2>1. Init => \E n \in Nat : AtMost(n)
    BY FS_CardinalityType DEF Init, AtMost
  <2> QED BY <2>1 DEF Spec
<1>5. (\A n \in Nat : Spec => (AtMost(n) ~> left = {})) => (Spec => \A n \in Nat : (AtMost(n) ~> left = {}))
  OBVIOUS
<1>6. Spec => \A n \in Nat : (AtMost(n) ~> left = {})
  BY <1>3, <1>5
<1>7. ASSUME NEW n \in Nat PROVE Spec => (AtMost(n) => Ends)
  <2>1. Spec => (AtMost(n) ~> left = {})
    BY <1>3
  <2> QED BY <2>1, PTL DEF Ends
<1> QED BY <1>4, <1>7
=============================================================================
