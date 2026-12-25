---------------------------- MODULE ChopProofs ----------------------------
EXTENDS Chop, NaturalsInduction, TLAPS

Inv == TypeOK /\ FullParts

LEMMA Products == \A a, b \in Int : (a + 1) * b = a * b + b /\ (a + 1 - 1) * b = a * b
OBVIOUS

LEMMA Initial == Init => Inv
BY DEF Init, Inv, TypeOK, FullParts

LEMMA Preserved == Inv /\ [Cut]_vars => Inv'
<1> SUFFICES ASSUME Inv, Cut PROVE Inv'
  BY DEF Inv, TypeOK, FullParts, vars
<1>1. TypeOK'
  BY DEF Inv, TypeOK, Cut
<1>2. start = parts * size /\ parts' = parts + 1 /\ size' = size /\ length' = length /\ parts \in Nat /\ size \in Nat \ {0}
  BY DEF Inv, TypeOK, FullParts, Cut
<1>3. parts' * size' = parts * size + size /\ (parts' - 1) * size' = parts * size
  BY <1>2, Products
<1>4. start' = IF start + size < length THEN start + size ELSE length
  BY DEF Cut
<1>5. start < length /\ start \in Nat /\ length \in Nat
  BY DEF Cut, Inv, TypeOK
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Inv, FullParts

THEOREM Invariant == Spec => []Inv
BY Initial, Preserved, PTL DEF Spec

THEOREM Bounded == ASSUME NEW wanted \in Nat PROVE Inv => AtMost(wanted)
<1> SUFFICES ASSUME Inv, length <= size * wanted, parts > wanted PROVE FALSE
  BY DEF AtMost, Inv, TypeOK
<1>1. parts \in Nat /\ size \in Nat \ {0} /\ start \in Nat /\ length \in Nat /\ start <= length
  BY DEF Inv, TypeOK
<1>2. (parts - 1) * size < start
  BY <1>1 DEF Inv, FullParts
<1>3. \A a, b, c \in Nat : a <= b => c * a <= b * c
  OBVIOUS
<1>4. size * wanted <= (parts - 1) * size
  BY <1>1, <1>3
<1>5. (parts - 1) * size \in Int /\ size * wanted \in Int
  BY <1>1
<1>6. length <= size * wanted
  OBVIOUS
<1>7. \A x, y \in Int : length <= x /\ x <= y /\ y < start => FALSE
  BY <1>1
<1> QED BY ONLY <1>2, <1>4, <1>5, <1>6, <1>7

AtMostLeft(n) == Inv /\ length - start <= n

THEOREM Termination == Spec => Terminates
<1> DEFINE P(n) == Spec => (AtMostLeft(n) ~> start = length)
<1>1. P(0)
  <2>1. AtMostLeft(0) => start = length
    BY DEF AtMostLeft, Inv, TypeOK
  <2> QED BY <2>1, PTL
<1>2. ASSUME NEW n, n \in Nat PROVE P(n) => P(n + 1)
  <2>1. AtMostLeft(n + 1) /\ [Cut]_vars => AtMostLeft(n + 1)'
    BY <1>2, Preserved DEF AtMostLeft, Inv, TypeOK, Cut, vars
  <2>2. AtMostLeft(n + 1) /\ <<Cut>>_vars => AtMostLeft(n)'
    BY <1>2, Preserved DEF AtMostLeft, Inv, TypeOK, Cut, vars
  <2>3. AtMostLeft(n + 1) => start = length \/ ENABLED <<Cut>>_vars
    <3> SUFFICES ASSUME AtMostLeft(n + 1), start < length PROVE ENABLED <<Cut>>_vars
      BY DEF AtMostLeft, Inv, TypeOK
    <3>1. parts + 1 # parts
      BY DEF AtMostLeft, Inv, TypeOK
    <3> QED BY <3>1, ExpandENABLED DEF Cut, vars
  <2>4. Spec => (AtMostLeft(n + 1) ~> AtMostLeft(n) \/ start = length)
    BY <2>1, <2>2, <2>3, PTL DEF Spec
  <2> QED BY <2>4, PTL
<1>3. \A n \in Nat : P(n)
  <2> HIDE DEF P
  <2> QED BY <1>1, <1>2, NatInduction, Isa
<1>4. PICK n : n \in Nat /\ (Init => AtMostLeft(n))
  <2>1. CASE Init
    BY <2>1, Initial DEF AtMostLeft, Init
  <2>2. CASE ~Init
    BY <2>2, 0 \in Nat
  <2> QED BY <2>1, <2>2
<1>5. Spec => (AtMostLeft(n) ~> start = length)
  BY <1>3, <1>4
<1> QED BY <1>4, <1>5, PTL DEF Spec, Terminates

(* An element moves n places to the right, and around the end. *)
THEOREM Rotation ==
  ASSUME NEW S, NEW s \in Seq(S), NEW n \in 0..Len(s)
  PROVE  /\ Rotate(s, n) \in Seq(S) /\ Len(Rotate(s, n)) = Len(s)
         /\ \A i \in 1..Len(s) : s[i] = Rotate(s, n)[IF i + n <= Len(s) THEN i + n ELSE i + n - Len(s)]
         /\ Rotate(Rotate(s, n), Len(s) - n) = s
<1> DEFINE m == Len(s) - n
           back == SubSeq(s, m + 1, Len(s))
           front == SubSeq(s, 1, m)
<1>1. Len(s) \in Nat /\ n \in Nat /\ m \in Nat /\ m + n = Len(s)
  OBVIOUS
<1>2. front \in Seq(S) /\ Len(front) = m /\ \A i \in 1..m : front[i] = s[i]
  BY <1>1
<1>3. back \in Seq(S) /\ Len(back) = n /\ \A i \in 1..n : back[i] = s[m + i]
  BY <1>1
<1>4. Rotate(s, n) = back \o front
  BY DEF Rotate
<1> HIDE DEF back, front
<1>5. back \o front \in Seq(S) /\ Len(back \o front) = Len(s)
  BY <1>1, <1>2, <1>3
<1>6. \A i \in 1..Len(s) : (back \o front)[i] = IF i <= n THEN s[m + i] ELSE s[i - n]
  BY <1>1, <1>2, <1>3
<1>7. \A i \in 1..Len(s) : s[i] = (back \o front)[IF i + n <= Len(s) THEN i + n ELSE i + n - Len(s)]
  BY <1>1, <1>6
<1>8. Rotate(back \o front, m) = SubSeq(back \o front, n + 1, Len(s)) \o SubSeq(back \o front, 1, n)
  BY <1>1, <1>5 DEF Rotate
<1> DEFINE one == SubSeq(back \o front, n + 1, Len(s))
           two == SubSeq(back \o front, 1, n)
<1>9. one \in Seq(S) /\ Len(one) = m /\ \A i \in 1..m : one[i] = s[i]
  BY <1>1, <1>5, <1>6
<1>10. two \in Seq(S) /\ Len(two) = n /\ \A i \in 1..n : two[i] = s[m + i]
  BY <1>1, <1>5, <1>6
<1> HIDE DEF one, two
<1>11. one \o two \in Seq(S) /\ Len(one \o two) = Len(s) /\ \A i \in 1..Len(s) : (one \o two)[i] = s[i]
  BY <1>1, <1>9, <1>10
<1>12. one \o two = s
  BY <1>11
<1> QED BY <1>4, <1>5, <1>7, <1>8, <1>12 DEF one, two
=============================================================================
