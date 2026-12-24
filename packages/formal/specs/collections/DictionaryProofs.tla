-------------------------- MODULE DictionaryProofs --------------------------
EXTENDS Dictionary, NaturalsInduction, SequenceTheorems, TLAPS

THEOREM Irreflexive ==
  ASSUME NEW S, NEW R, IsStrictOrder(R, S), NEW a \in Seq(S)
  PROVE  ~Before(R, a, a)
<1> SUFFICES ASSUME NEW n \in Nat \ {0}, BeforeAt(R, a, a, n) PROVE FALSE
  BY DEF Before
<1>1. n \in 1..Len(a) /\ <<a[n], a[n]>> \in R
  BY DEF BeforeAt
<1> QED BY <1>1 DEF IsStrictOrder

THEOREM Transitive ==
  ASSUME NEW S, NEW R, IsStrictOrder(R, S), NEW a \in Seq(S), NEW b \in Seq(S), NEW c \in Seq(S), Before(R, a, b), Before(R, b, c)
  PROVE  Before(R, a, c)
<1>1. PICK m \in Nat \ {0} : BeforeAt(R, a, b, m)
  BY DEF Before
<1>2. PICK n \in Nat \ {0} : BeforeAt(R, b, c, n)
  BY DEF Before
<1>3. Len(a) \in Nat /\ Len(b) \in Nat /\ Len(c) \in Nat
  OBVIOUS
<1>4. (\A i \in 1..Len(a) : a[i] \in S) /\ (\A i \in 1..Len(b) : b[i] \in S) /\ (\A i \in 1..Len(c) : c[i] \in S)
  OBVIOUS
<1>5. CASE m < n
  <2>1. m <= Len(c) /\ m <= Len(a) + 1
    BY <1>1, <1>2, <1>3, <1>5 DEF BeforeAt
  <2>2. SameUntil(a, c, m)
    BY <1>1, <1>2, <1>3, <1>5 DEF BeforeAt, SameUntil
  <2>3. b[m] = c[m]
    BY <1>1, <1>2, <1>5 DEF BeforeAt, SameUntil
  <2>4. BeforeAt(R, a, c, m)
    BY <1>1, <2>1, <2>2, <2>3 DEF BeforeAt
  <2> QED BY <2>4 DEF Before
<1>6. CASE n < m
  <2>1. n <= Len(c) /\ n <= Len(a) /\ n <= Len(b)
    BY <1>1, <1>2, <1>3, <1>6 DEF BeforeAt
  <2>2. SameUntil(a, c, n) /\ a[n] = b[n]
    BY <1>1, <1>2, <1>3, <1>6 DEF BeforeAt, SameUntil
  <2>3. BeforeAt(R, a, c, n)
    BY <1>2, <1>3, <2>1, <2>2 DEF BeforeAt
  <2> QED BY <2>3 DEF Before
<1>7. CASE m = n
  <2>1. SameUntil(a, c, n)
    BY <1>1, <1>2, <1>7 DEF BeforeAt, SameUntil
  <2>2. n <= Len(a) => <<a[n], c[n]>> \in R
    <3> SUFFICES ASSUME n <= Len(a) PROVE <<a[n], c[n]>> \in R
      OBVIOUS
    <3>1. n \in 1..Len(a) /\ n \in 1..Len(b) /\ n \in 1..Len(c)
      BY <1>1, <1>2, <1>3, <1>7 DEF BeforeAt
    <3>2. <<a[n], b[n]>> \in R /\ <<b[n], c[n]>> \in R
      BY <1>1, <1>2, <1>7, <3>1 DEF BeforeAt
    <3> QED BY <1>4, <3>1, <3>2 DEF IsStrictOrder
  <2>3. BeforeAt(R, a, c, n)
    BY <1>1, <1>2, <1>7, <2>1, <2>2 DEF BeforeAt
  <2> QED BY <2>3 DEF Before
<1> QED BY <1>5, <1>6, <1>7

THEOREM Total ==
  ASSUME NEW S, NEW R, IsStrictOrder(R, S), NEW a \in Seq(S), NEW b \in Seq(S)
  PROVE  a = b \/ Before(R, a, b) \/ Before(R, b, a)
<1> DEFINE Differ(n) == n \in Nat \ {0} /\ (n <= Len(a) \/ n <= Len(b)) /\ ~(n <= Len(a) /\ n <= Len(b) /\ a[n] = b[n])
<1>1. Len(a) \in Nat /\ Len(b) \in Nat
  OBVIOUS
<1>2. CASE \A n \in Nat : ~Differ(n)
  <2>1. Len(a) = Len(b)
    <3>1. CASE Len(a) < Len(b)
      BY <1>1, <1>2, <3>1
    <3>2. CASE Len(b) < Len(a)
      BY <1>1, <1>2, <3>2
    <3> QED BY <1>1, <3>1, <3>2
  <2>2. \A i \in 1..Len(a) : a[i] = b[i]
    BY <1>1, <1>2, <2>1
  <2> QED BY <2>1, <2>2, SeqEqual
<1>3. CASE \E n \in Nat : Differ(n)
  <2>1. PICK n \in Nat : Differ(n) /\ \A k \in 0..(n - 1) : ~Differ(k)
    <3> HIDE DEF Differ
    <3> QED BY <1>3, SmallestNatural, Isa
  <2>2. n \in Nat \ {0}
    BY <2>1
  <2>3. ASSUME NEW k \in 1..(n - 1) PROVE k <= Len(a) /\ k <= Len(b) /\ a[k] = b[k]
    <3>1. k <= Len(a) \/ k <= Len(b)
      BY <1>1, <2>1, <2>2, <2>3
    <3>2. ~Differ(k)
      BY <2>1, <2>2, <2>3
    <3> QED BY <2>2, <2>3, <3>1, <3>2
  <2>4. SameUntil(a, b, n) /\ SameUntil(b, a, n)
    BY <2>3 DEF SameUntil
  <2>5. n <= Len(a) + 1 /\ n <= Len(b) + 1
    <3>1. CASE n = 1
      BY <1>1, <3>1
    <3>2. CASE n # 1
      <4>1. n - 1 \in 1..(n - 1)
        BY <2>2, <3>2
      <4> QED BY <1>1, <2>2, <2>3, <4>1
    <3> QED BY <3>1, <3>2
  <2>6. CASE n <= Len(a) /\ n <= Len(b)
    <3>1. a[n] \in S /\ b[n] \in S /\ a[n] # b[n]
      BY <1>1, <2>1, <2>2, <2>6
    <3>2. <<a[n], b[n]>> \in R \/ <<b[n], a[n]>> \in R
      BY <3>1 DEF IsStrictOrder
    <3>3. BeforeAt(R, a, b, n) \/ BeforeAt(R, b, a, n)
      BY <2>4, <2>5, <2>6, <3>2 DEF BeforeAt
    <3> QED BY <2>2, <3>3 DEF Before
  <2>7. CASE ~(n <= Len(a))
    <3>1. BeforeAt(R, a, b, n)
      BY <2>1, <2>4, <2>5, <2>7 DEF BeforeAt
    <3> QED BY <2>2, <3>1 DEF Before
  <2>8. CASE ~(n <= Len(b))
    <3>1. BeforeAt(R, b, a, n)
      BY <2>1, <2>4, <2>5, <2>8 DEF BeforeAt
    <3> QED BY <2>2, <3>1 DEF Before
  <2> QED BY <2>6, <2>7, <2>8
<1> QED BY <1>2, <1>3

THEOREM DictionaryOrder ==
  ASSUME NEW S, NEW R, IsStrictOrder(R, S)
  PROVE  IsStrictOrder({pair \in Seq(S) \X Seq(S) : Before(R, pair[1], pair[2])}, Seq(S))
<1> DEFINE D == {pair \in Seq(S) \X Seq(S) : Before(R, pair[1], pair[2])}
<1>1. D \subseteq Seq(S) \X Seq(S)
  OBVIOUS
<1>2. \A a, b \in Seq(S) : <<a, b>> \in D <=> Before(R, a, b)
  OBVIOUS
<1> HIDE DEF D
<1>3. \A a \in Seq(S) : <<a, a>> \notin D
  BY <1>2, Irreflexive
<1>4. \A a, b, c \in Seq(S) : <<a, b>> \in D /\ <<b, c>> \in D => <<a, c>> \in D
  BY <1>2, Transitive
<1>5. \A a, b \in Seq(S) : a = b \/ <<a, b>> \in D \/ <<b, a>> \in D
  BY <1>2, Total
<1>6. IsStrictOrder(D, Seq(S))
  BY <1>1, <1>3, <1>4, <1>5 DEF IsStrictOrder
<1> QED BY <1>6 DEF D
=============================================================================
