----------------------------- MODULE GapProofs -----------------------------
EXTENDS Gap, TLAPS

Types ==
  /\ wall \in Int /\ change \in Int /\ before \in Int /\ after \in Int /\ lo \in Int /\ hi \in Int
  /\ change + before <= wall /\ wall < change + after
Inv == Types /\ AlwaysAround

LEMMA Halves == \A a, b \in Int : a + 1 < b => LET m == a + ((b - a) \div 2) IN m \in Int /\ a < m /\ m < b
<1> SUFFICES ASSUME NEW a \in Int, NEW b \in Int, a + 1 < b
             PROVE  LET m == a + ((b - a) \div 2) IN m \in Int /\ a < m /\ m < b
  OBVIOUS
<1> DEFINE d == b - a  h == d \div 2
<1>1. d \in Int /\ d >= 2
  OBVIOUS
<1>2. h \in Int /\ 2 * h <= d /\ d < 2 * h + 2
  BY <1>1
<1> HIDE DEF h
<1> QED BY <1>1, <1>2

LEMMA Step ==
  ASSUME Inv, Next
  PROVE  Inv' /\ hi' - lo' < hi - lo /\ hi' - lo' > 0
<1> DEFINE mid == lo + ((hi - lo) \div 2)
<1>1. mid \in Int /\ lo < mid /\ mid < hi
  BY Halves DEF Inv, Types, Next
<1>2. /\ UNCHANGED <<wall, change, before, after>>
      /\ IF Wall(mid) <= wall THEN lo' = mid /\ hi' = hi ELSE lo' = lo /\ hi' = mid
  BY DEF Next
<1> HIDE DEF mid
(* The loop asks whether mid is before the change *)
<1>3. Wall(mid) <= wall <=> mid < change
  BY <1>1 DEF Wall, Inv, Types
<1> QED BY <1>1, <1>2, <1>3 DEF Inv, Types, AlwaysAround

THEOREM Safe == Spec => [](EndsBeforeChange /\ AlwaysAround) /\ GetsShorter
<1>1. Init => Inv
  BY EdgesNat DEF Init, Inv, Types, AlwaysAround
<1>2. Inv /\ [Next]_vars => Inv'
  <2>1. Inv /\ UNCHANGED vars => Inv'
    BY DEF Inv, Types, AlwaysAround, vars
  <2> QED BY <2>1, Step
<1>3. Inv => EndsBeforeChange /\ AlwaysAround
  BY DEF Inv, Types, EndsBeforeChange, AlwaysAround
<1>4. Inv /\ [Next]_vars => [hi' - lo' < hi - lo /\ hi' - lo' > 0]_vars
  BY Step
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF Spec, GetsShorter
=============================================================================
