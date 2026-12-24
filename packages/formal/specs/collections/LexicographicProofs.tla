------------------------- MODULE LexicographicProofs -------------------------
EXTENDS Lexicographic, NaturalsInduction, SequenceTheorems, TLAPS

AllWords == Seq(Int)

THEOREM Irreflexive == \A a \in AllWords : ~Less(a, a)
BY DEF AllWords, Less, LessAt

THEOREM Transitive ==
  ASSUME NEW a \in AllWords, NEW b \in AllWords, NEW c \in AllWords, Less(a, b), Less(b, c)
  PROVE  Less(a, c)
<1>1. PICK m \in Nat \ {0} : LessAt(a, b, m)
  BY DEF Less
<1>2. PICK n \in Nat \ {0} : LessAt(b, c, n)
  BY DEF Less
<1>3. Len(a) \in Nat /\ Len(b) \in Nat /\ Len(c) \in Nat
  BY DEF AllWords
<1>4. (\A i \in 1..Len(a) : a[i] \in Int) /\ (\A i \in 1..Len(b) : b[i] \in Int) /\ (\A i \in 1..Len(c) : c[i] \in Int)
  BY DEF AllWords
<1>5. CASE m < n
  <2>1. m <= Len(c) /\ m <= Len(a) + 1
    BY <1>1, <1>2, <1>3, <1>5 DEF LessAt
  <2>2. SameBefore(a, c, m)
    BY <1>1, <1>2, <1>3, <1>5 DEF LessAt, SameBefore
  <2>3. b[m] = c[m]
    BY <1>1, <1>2, <1>5 DEF LessAt, SameBefore
  <2>4. LessAt(a, c, m)
    BY <1>1, <2>1, <2>2, <2>3 DEF LessAt
  <2> QED BY <2>4 DEF Less
<1>6. CASE n < m
  <2>1. n <= Len(c) /\ n <= Len(a) /\ n <= Len(b)
    BY <1>1, <1>2, <1>3, <1>6 DEF LessAt
  <2>2. SameBefore(a, c, n) /\ a[n] = b[n]
    BY <1>1, <1>2, <1>3, <1>6 DEF LessAt, SameBefore
  <2>3. LessAt(a, c, n)
    BY <1>2, <1>3, <2>1, <2>2 DEF LessAt
  <2> QED BY <2>3 DEF Less
<1>7. CASE m = n
  <2>1. SameBefore(a, c, n)
    BY <1>1, <1>2, <1>7 DEF LessAt, SameBefore
  <2>2. n <= Len(a) => a[n] < c[n]
    <3> SUFFICES ASSUME n <= Len(a) PROVE a[n] < c[n]
      OBVIOUS
    <3>1. n \in 1..Len(a) /\ n \in 1..Len(b) /\ n \in 1..Len(c)
      BY <1>1, <1>2, <1>3, <1>7 DEF LessAt
    <3>2. a[n] < b[n] /\ b[n] < c[n]
      BY <1>1, <1>2, <1>7, <3>1 DEF LessAt
    <3> QED BY <1>4, <3>1, <3>2
  <2>3. LessAt(a, c, n)
    BY <1>1, <1>2, <1>7, <2>1, <2>2 DEF LessAt
  <2> QED BY <2>3 DEF Less
<1> QED BY <1>5, <1>6, <1>7

THEOREM Total ==
  ASSUME NEW a \in AllWords, NEW b \in AllWords
  PROVE  a = b \/ Less(a, b) \/ Less(b, a)
<1> DEFINE Differ(n) == n \in Nat \ {0} /\ (n <= Len(a) \/ n <= Len(b)) /\ ~(n <= Len(a) /\ n <= Len(b) /\ a[n] = b[n])
<1>1. Len(a) \in Nat /\ Len(b) \in Nat
  BY DEF AllWords
<1>2. CASE \A n \in Nat : ~Differ(n)
  <2>1. Len(a) = Len(b)
    <3>1. CASE Len(a) < Len(b)
      BY <1>1, <1>2, <3>1
    <3>2. CASE Len(b) < Len(a)
      BY <1>1, <1>2, <3>2
    <3> QED BY <1>1, <3>1, <3>2
  <2>2. \A i \in 1..Len(a) : a[i] = b[i]
    BY <1>1, <1>2, <2>1
  <2> QED BY <2>1, <2>2, SeqEqual DEF AllWords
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
  <2>4. SameBefore(a, b, n) /\ SameBefore(b, a, n)
    BY <2>3 DEF SameBefore
  <2>5. n <= Len(a) + 1 /\ n <= Len(b) + 1
    <3>1. CASE n = 1
      BY <1>1, <3>1
    <3>2. CASE n # 1
      <4>1. n - 1 \in 1..(n - 1)
        BY <2>2, <3>2
      <4> QED BY <1>1, <2>2, <2>3, <4>1
    <3> QED BY <3>1, <3>2
  <2>6. CASE n <= Len(a) /\ n <= Len(b)
    <3>1. a[n] \in Int /\ b[n] \in Int /\ a[n] # b[n]
      BY <1>1, <2>1, <2>2, <2>6 DEF AllWords
    <3>2. a[n] < b[n] \/ b[n] < a[n]
      BY <3>1
    <3>3. LessAt(a, b, n) \/ LessAt(b, a, n)
      BY <2>4, <2>5, <2>6, <3>2 DEF LessAt
    <3> QED BY <2>2, <3>3 DEF Less
  <2>7. CASE ~(n <= Len(a))
    <3>1. LessAt(a, b, n)
      BY <2>1, <2>4, <2>5, <2>7 DEF LessAt
    <3> QED BY <2>2, <3>1 DEF Less
  <2>8. CASE ~(n <= Len(b))
    <3>1. LessAt(b, a, n)
      BY <2>1, <2>4, <2>5, <2>8 DEF LessAt
    <3> QED BY <2>2, <3>1 DEF Less
  <2> QED BY <2>6, <2>7, <2>8
<1> QED BY <1>2, <1>3

THEOREM Asymmetric == \A a, b \in AllWords : Less(a, b) => ~Less(b, a)
BY Irreflexive, Transitive

THEOREM PrefixIsLess ==
  ASSUME NEW p \in AllWords, NEW w \in AllWords, IsPrefix(p, w), p # w
  PROVE  Less(p, w)
<1>1. Len(p) \in Nat /\ Len(w) \in Nat
  BY DEF AllWords
<1>2. Len(p) # Len(w)
  BY SeqEqual DEF IsPrefix, AllWords
<1>3. LessAt(p, w, Len(p) + 1)
  BY <1>1, <1>2 DEF IsPrefix, LessAt, SameBefore
<1> QED BY <1>1, <1>3 DEF Less

(* Two prefixes of one word with one length are the same word. *)
THEOREM PrefixByLength ==
  ASSUME NEW p \in AllWords, NEW q \in AllWords, NEW w \in AllWords, IsPrefix(p, w), IsPrefix(q, w), Len(p) = Len(q)
  PROVE  p = q
BY SeqEqual DEF IsPrefix, AllWords

(* Among the prefixes of a word that a set holds, one is the longest. *)
THEOREM LongestPrefix ==
  ASSUME NEW held \in SUBSET AllWords, NEW w \in AllWords, \E p \in held : IsPrefix(p, w)
  PROVE  \E p \in held : IsPrefix(p, w) /\ \A q \in held \ {p} : IsPrefix(q, w) => Len(q) < Len(p)
<1> DEFINE Short(n) == \E p \in held : IsPrefix(p, w) /\ Len(p) = Len(w) - n
<1>1. Len(w) \in Nat /\ \A p \in held : Len(p) \in Nat
  BY DEF AllWords
<1>2. \E n \in Nat : Short(n)
  <2>1. PICK p \in held : IsPrefix(p, w)
    OBVIOUS
  <2>2. Len(w) - Len(p) \in Nat /\ Len(p) = Len(w) - (Len(w) - Len(p))
    BY <1>1, <2>1 DEF IsPrefix
  <2> QED BY <2>1, <2>2
<1>3. PICK n \in Nat : Short(n) /\ \A k \in 0..(n - 1) : ~Short(k)
  <2> HIDE DEF Short
  <2> QED BY <1>2, SmallestNatural, Isa
<1>4. PICK p \in held : IsPrefix(p, w) /\ Len(p) = Len(w) - n
  BY <1>3
<1>5. ASSUME NEW q \in held \ {p}, IsPrefix(q, w) PROVE Len(q) < Len(p)
  <2>1. Len(q) # Len(p)
    BY <1>4, <1>5, PrefixByLength
  <2>2. CASE Len(q) > Len(p)
    <3>1. Len(w) - Len(q) \in 0..(n - 1) /\ Len(q) = Len(w) - (Len(w) - Len(q))
      BY <1>1, <1>4, <1>5, <2>2 DEF IsPrefix
    <3> QED BY <1>3, <1>5, <3>1
  <2> QED BY <1>1, <2>1, <2>2
<1> QED BY <1>4, <1>5
=============================================================================
