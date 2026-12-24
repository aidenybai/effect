----------------------------- MODULE CalendarProofs ---------------------------
EXTENDS Calendar, NaturalsInduction, TLAPS

LEMMA Least ==
  ASSUME NEW S \in SUBSET Nat, NEW x \in S
  PROVE  \E y \in S : \A z \in S : y <= z
<1> DEFINE P(n) == n \in S
<1>1. \E m \in Nat : P(m) /\ \A k \in 0..(m - 1) : ~P(k)
  <2>1. x \in Nat /\ P(x)
    OBVIOUS
  <2> HIDE DEF P
  <2> QED BY <2>1, SmallestNatural, Isa
<1> QED BY <1>1

LEMMA FirstExists ==
  ASSUME Constants
  PROVE  \E y \in 0..(Radix - 1) : IsFirst(y)
<1>1. Low \in SUBSET Nat /\ (\E x \in Low : TRUE) /\ Low \subseteq 0..(Radix - 1)
  BY DEF Constants
<1> QED BY <1>1, Least DEF IsFirst

LEMMA BehindExists ==
  ASSUME Constants, NEW x \in Nat, NEW y \in Low, x < y
  PROVE  \E z \in 0..(Radix - 1) : IsBehind(x, z)
<1> DEFINE S == {z \in Low : x < z}
<1>1. S \in SUBSET Nat /\ y \in S /\ Low \subseteq 0..(Radix - 1)
  BY DEF Constants
<1>2. PICK z \in S : \A k \in S : z <= k
  BY <1>1, Least
<1> QED BY <1>1, <1>2 DEF IsBehind

Inv == TypeOK /\ Later /\ NothingSkipped /\ Matches

LEMMA InitInv == Constants /\ Horizon \in Nat /\ Init => Inv
<1> SUFFICES ASSUME Constants, Horizon \in Nat, Init PROVE Inv
  OBVIOUS
<1>1. TypeOK /\ Later /\ Matches
  BY DEF Init, Constants, TypeOK, Later, Matches, Before
<1>2. NothingSkipped
  <2> SUFFICES ASSUME NEW h \in High, NEW l \in Low, Before(high0, low0, h, l), Before(h, l, high, low)
               PROVE  FALSE
    BY DEF NothingSkipped
  <2>1. h \in Nat /\ l \in 0..(Radix - 1) /\ Radix \in Nat /\ high0 \in Nat /\ low0 \in Nat
    BY DEF Constants, Init
  <2> QED BY <2>1 DEF Init, Before
<1> QED BY <1>1, <1>2 DEF Inv

LEMMA NextInv == Constants /\ Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Constants, Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1> USE DEF Inv, TypeOK
<1>0. /\ Radix \in Nat /\ High \subseteq Nat /\ Low \subseteq 0..(Radix - 1)
      /\ \A l \in Low : l \in Nat
  BY DEF Constants
<1>1. CASE Jump
  <2>1. TypeOK' /\ Matches'
    BY <1>1 DEF Jump, Matches
  <2>2. Later'
    BY <1>0, <1>1 DEF Jump, Later, Before, IsBehind
  <2>3. NothingSkipped'
    <3> SUFFICES ASSUME NEW h \in High, NEW l \in Low, Before(high0, low0, h, l),
                        Before(h, l, high, low')
                 PROVE  FALSE
      BY <1>1 DEF Jump, NothingSkipped, Before
    <3>1. ~Before(h, l, high, low) /\ l # low
      BY <1>1 DEF NothingSkipped, Jump
    <3>2. h = high /\ low < l /\ l < low'
      BY <1>0, <1>1, <3>1 DEF Before, Jump
    <3> QED BY <1>0, <1>1, <3>2 DEF Jump, IsBehind
  <2> QED BY <2>1, <2>2, <2>3
<1>2. CASE Carry
  <2>1. TypeOK' /\ Matches'
    BY <1>2 DEF Carry, Matches
  <2>2. Later'
    BY <1>0, <1>2 DEF Carry, Later, Before
  <2>3. NothingSkipped'
    <3> SUFFICES ASSUME NEW h \in High, NEW l \in Low, Before(high0, low0, h, l),
                        Before(h, l, high + 1, low')
                 PROVE  FALSE
      BY <1>2 DEF Carry, NothingSkipped, Before
    <3>1. ~Before(h, l, high, low)
      BY DEF NothingSkipped
    <3>2. ~(l < low') /\ h \in Nat
      BY <1>0, <1>2 DEF Carry, IsFirst
    <3>3. h = high /\ low <= l
      BY <1>0, <3>1, <3>2 DEF Before
    <3> QED BY <1>0, <1>2, <3>3 DEF Carry
  <2> QED BY <2>1, <2>2, <2>3
<1>3. CASE Find
  BY <1>3 DEF Find, Later, NothingSkipped, Matches, Before
<1>4. CASE UNCHANGED vars
  BY <1>4 DEF vars, Later, NothingSkipped, Matches, Before
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF Next

THEOREM Safety ==
  ASSUME Constants, Horizon \in Nat
  PROVE  Spec => [](TypeOK /\ Later /\ NothingSkipped /\ Matches)
BY InitInv, NextInv, PTL DEF Spec, Inv

(* The search still has the day T, which the rule allows, in front of it.  *)
Ahead(T) ==
  /\ ~isDone
  /\ T \in High
  /\ high < T \/ (high = T /\ \E y \in Low : low <= y)

Measure(T) == 2 * (T - high) + (IF low \in Low THEN 0 ELSE 1)

Near(T, n) == Ahead(T) /\ Measure(T) <= n

LEMMA Closer ==
  ASSUME Constants, Inv, NEW T \in Nat, NEW n \in Nat, Near(T, n), Next
  PROVE  isDone' \/ (n > 0 /\ Near(T, n - 1)')
<1>1. /\ high \in Nat /\ low \in 0..(Radix - 1) /\ Radix \in Nat /\ isDone \in BOOLEAN
      /\ Low \subseteq 0..(Radix - 1) /\ T \in High
  BY DEF Inv, TypeOK, Constants, Near, Ahead
<1>2. CASE Jump
  <2>1. low \notin Low /\ low' \in Low /\ high' = high /\ isDone' = isDone
    BY <1>2 DEF Jump, IsBehind
  <2>2. n > 0 /\ Measure(T)' <= n - 1
    BY <1>1, <2>1 DEF Near, Ahead, Measure
  <2>3. Ahead(T)'
    BY <1>1, <2>1 DEF Near, Ahead
  <2> QED BY <2>2, <2>3 DEF Near
<1>3. CASE Carry
  <2>1. low' \in Low /\ high' = high + 1 /\ isDone' = isDone
    BY <1>3 DEF Carry, IsFirst
  <2>2. high < T
    BY <1>1, <1>3 DEF Carry, Near, Ahead
  <2>3. n > 0 /\ Measure(T)' <= n - 1
    BY <1>1, <2>1, <2>2 DEF Near, Measure
  <2>4. Ahead(T)'
    BY <1>1, <2>1, <2>2 DEF Near, Ahead
  <2> QED BY <2>3, <2>4 DEF Near
<1>4. CASE Find
  BY <1>4 DEF Find
<1> QED BY <1>2, <1>3, <1>4 DEF Next

LEMMA CanStep ==
  ASSUME Constants, Inv, ~isDone
  PROVE  ENABLED <<Next>>_vars
<1>1. high \in Nat /\ low \in Nat /\ low \in 0..(Radix - 1) /\ Low \subseteq Nat
  BY DEF Inv, TypeOK, Constants
<1>2. PICK f \in 0..(Radix - 1) : IsFirst(f)
  BY FirstExists
<1>3. CASE low \in Low /\ high \in High
  BY <1>3, ExpandENABLED DEF Next, Jump, Carry, Find, vars, IsFirst, IsBehind
<1>4. CASE low \in Low /\ high \notin High
  BY <1>1, <1>2, <1>4, ExpandENABLED DEF Next, Jump, Carry, Find, vars, IsFirst, IsBehind
<1>5. CASE low \notin Low /\ \A y \in Low : y <= low
  BY <1>1, <1>2, <1>5, ExpandENABLED DEF Next, Jump, Carry, Find, vars, IsFirst, IsBehind
<1>6. CASE low \notin Low /\ \E y \in Low : ~(y <= low)
  <2>1. PICK z \in 0..(Radix - 1) : IsBehind(low, z)
    BY <1>1, <1>6, BehindExists
  <2>2. z # low
    BY <1>6, <2>1 DEF IsBehind
  <2> QED BY <1>6, <2>1, <2>2, ExpandENABLED DEF Next, Jump, Carry, Find, vars, IsFirst, IsBehind
<1> QED BY <1>3, <1>4, <1>5, <1>6

THEOREM Liveness ==
  ASSUME Constants, Horizon \in Nat, NEW T, T \in High
  PROVE  Spec => (high0 < T => <>isDone)
<1>0. T \in Nat
  BY DEF Constants
<1> DEFINE Reaches(n) == Spec => [](Near(T, n) => <>isDone)
<1>1. Spec => []Inv
  BY InitInv, NextInv, PTL DEF Spec
<1>2. \A n \in Nat : Reaches(n)
  <2>1. ASSUME NEW n \in Nat
        PROVE  /\ Inv /\ Near(T, n) /\ [Next]_vars => Near(T, n)' \/ isDone' \/ (n > 0 /\ Near(T, n - 1)')
               /\ Inv /\ Near(T, n) /\ <<Next>>_vars => isDone' \/ (n > 0 /\ Near(T, n - 1)')
               /\ Inv /\ Near(T, n) => ENABLED <<Next>>_vars
    <3>1. ASSUME Inv, Near(T, n), Next PROVE isDone' \/ (n > 0 /\ Near(T, n - 1)')
      BY <1>0, <3>1, Closer
    <3>2. ASSUME Near(T, n), UNCHANGED vars PROVE Near(T, n)'
      BY <3>2 DEF Near, Ahead, Measure, vars
    <3>3. ASSUME Inv, Near(T, n) PROVE ENABLED <<Next>>_vars
      BY <3>3, CanStep DEF Near, Ahead
    <3> QED BY <3>1, <3>2, <3>3
  <2>2. Reaches(0)
    <3>1. ~(0 > 0)
      OBVIOUS
    <3>2. /\ Inv /\ Near(T, 0) /\ [Next]_vars => Near(T, 0)' \/ isDone'
          /\ Inv /\ Near(T, 0) /\ <<Next>>_vars => isDone'
          /\ Inv /\ Near(T, 0) => ENABLED <<Next>>_vars
      BY <2>1, <3>1
    <3> QED BY <1>1, <3>2, PTL DEF Spec
  <2>3. ASSUME NEW n, n \in Nat PROVE Reaches(n) => Reaches(n + 1)
    <3>1. /\ Inv /\ Near(T, n + 1) /\ [Next]_vars => Near(T, n + 1)' \/ isDone' \/ Near(T, n)'
          /\ Inv /\ Near(T, n + 1) /\ <<Next>>_vars => isDone' \/ Near(T, n)'
          /\ Inv /\ Near(T, n + 1) => ENABLED <<Next>>_vars
      <4>1. PICK k \in Nat : k = n + 1 /\ k > 0 /\ k - 1 = n
        BY <2>3
      <4>2. /\ Inv /\ Near(T, k) /\ [Next]_vars => Near(T, k)' \/ isDone' \/ Near(T, k - 1)'
            /\ Inv /\ Near(T, k) /\ <<Next>>_vars => isDone' \/ Near(T, k - 1)'
            /\ Inv /\ Near(T, k) => ENABLED <<Next>>_vars
        BY <2>1
      <4> QED BY <4>1, <4>2
    <3> QED BY <1>1, <3>1, PTL DEF Spec
  <2> HIDE DEF Reaches
  <2> QED BY <2>2, <2>3, NatInduction, Isa
<1>3. Reaches(2 * T + 1)
  <2>1. 2 * T + 1 \in Nat
    BY <1>0
  <2> HIDE DEF Reaches
  <2> QED BY <1>2, <2>1
<1>4. Init /\ Inv /\ high0 < T => Near(T, 2 * T + 1)
  <2> SUFFICES ASSUME Init, Inv, high0 < T PROVE Near(T, 2 * T + 1)
    OBVIOUS
  <2>1. high \in Nat /\ high0 \in Nat /\ low \in Nat /\ Low # {} /\ \A y \in Low : y \in Nat
    BY DEF Inv, TypeOK, Constants
  <2>2. ~isDone /\ (high < T \/ (high = T /\ low = 0))
    BY <1>0, <2>1 DEF Init
  <2>3. Ahead(T)
    BY <2>1, <2>2 DEF Ahead
  <2> QED BY <1>0, <2>1, <2>3 DEF Near, Measure
<1> QED BY <1>1, <1>3, <1>4, PTL DEF Spec
===============================================================================
