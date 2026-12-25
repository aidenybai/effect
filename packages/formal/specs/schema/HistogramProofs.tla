--------------------------- MODULE HistogramProofs ---------------------------
EXTENDS Histogram, FiniteSetTheorems, NaturalsInduction, TLAPS

TypeOK ==
  /\ bounds \in [Indexes -> Int]
  /\ seen \in Seq(Int)
  /\ counts \in [0 .. Size -> Nat]
  /\ value \in Int
  /\ from \in 0 .. Size
  /\ to \in 0 .. Size
  /\ searching \in BOOLEAN

Search ==
  searching =>
    /\ from <= to
    /\ \A i \in 0 .. (from - 1) : bounds[i] < value
    /\ \A i \in to .. (Size - 1) : value <= bounds[i]

Inv == TypeOK /\ Sorted /\ Search /\ EachInItsBucket

(* The search looks inside the boundaries and halves the rest. *)
LEMMA MiddleInside ==
  ASSUME TypeOK, from < to
  PROVE  Middle \in from .. (to - 1)
<1> USE SizeType DEF TypeOK
<1> DEFINE d == to - from
<1>1. d \in Nat /\ d >= 1
  OBVIOUS
<1>2. d \div 2 \in 0 .. (d - 1)
  BY <1>1, Z3
<1>3. QED
  BY <1>1, <1>2 DEF Middle

(* With one boundary left, the special case of the search picks a side. *)
LEMMA MiddleIsFromWhenLast ==
  ASSUME TypeOK, from < to, Middle = from
  PROVE  to = from + 1
<1> USE SizeType DEF TypeOK
<1> DEFINE d == to - from
<1>1. d \in Nat /\ d >= 1
  OBVIOUS
<1>2. d \div 2 = 0
  BY <1>1 DEF Middle
<1>3. d = 1
  BY <1>1, <1>2, Z3
<1>4. QED
  BY <1>3

LEMMA NarrowKeepsSearch ==
  ASSUME Inv, Narrow
  PROVE  from' \in 0 .. Size /\ to' \in 0 .. Size /\ Search'
<1> USE SizeType DEF Inv, TypeOK
<1>1. from < to
  BY DEF Narrow, Search
<1>2. Middle \in from .. (to - 1) /\ Middle \in Indexes
  BY <1>1, MiddleInside DEF Indexes
<1>3. bounds[Middle] \in Int
  BY <1>2
<1>4. CASE value <= bounds[Middle]
  <2>1. Left = from /\ Right = Middle
    BY <1>4 DEF Left, Right
  <2>2. \A i \in Middle .. (Size - 1) : value <= bounds[i]
    BY <1>2, <1>3, <1>4 DEF Sorted, Indexes
  <2>3. CASE IsLast
    <3>1. Middle = from + 1 /\ from \in Indexes /\ bounds[from] \in Int
      BY <2>1, <2>3, <1>2 DEF IsLast, Indexes
    <3>2. from' = Chosen /\ to' = Chosen
      BY <2>3 DEF Narrow
    <3>3. CASE value <= bounds[from]
      <4>1. from' = from /\ to' = from
        BY <3>2, <3>3, <2>1 DEF Chosen
      <4>2. \A i \in from .. (Size - 1) : value <= bounds[i]
        BY <3>1, <3>3 DEF Sorted, Indexes
      <4>3. QED
        BY <4>1, <4>2 DEF Narrow, Search
    <3>4. CASE ~(value <= bounds[from])
      <4>1. from' = Middle /\ to' = Middle
        BY <3>2, <3>4, <2>1 DEF Chosen
      <4>2. \A i \in 0 .. (Middle - 1) : bounds[i] < value
        BY <3>1, <3>4 DEF Narrow, Search, Indexes
      <4>3. QED
        BY <4>1, <4>2, <2>2, <1>2 DEF Narrow, Search
    <3>5. QED
      BY <3>3, <3>4
  <2>4. CASE ~IsLast
    <3>1. from' = from /\ to' = Middle
      BY <2>1, <2>4 DEF Narrow
    <3>2. QED
      BY <3>1, <2>2, <1>2 DEF Narrow, Search
  <2>5. QED
    BY <2>3, <2>4
<1>5. CASE ~(value <= bounds[Middle])
  <2>1. Left = Middle /\ Right = to
    BY <1>5 DEF Left, Right
  <2>2. \A i \in 0 .. Middle : bounds[i] < value
    BY <1>2, <1>3, <1>5 DEF Sorted, Indexes
  <2>3. CASE IsLast
    <3>1. to = Middle + 1 /\ from' = to /\ to' = to
      BY <2>1, <2>3, <1>5 DEF IsLast, Narrow, Chosen
    <3>2. QED
      BY <3>1, <2>2, <1>2 DEF Narrow, Search
  <2>4. CASE ~IsLast
    <3>1. from' = Middle /\ to' = to
      BY <2>1, <2>4 DEF Narrow
    <3>2. QED
      BY <3>1, <2>2, <1>2 DEF Narrow, Search
  <2>5. QED
    BY <2>3, <2>4
<1>6. QED
  BY <1>4, <1>5

(* The end of the search is the bucket of the value, and its only one. *)
LEMMA FoundTheBucket ==
  ASSUME Inv, searching, from = to
  PROVE  \A i \in 0 .. Size : InBucket(value, i) <=> i = from
<1> USE SizeType DEF Inv, TypeOK
<1>1. InBucket(value, from)
  BY DEF Search, InBucket, Indexes
<1>2. ASSUME NEW i \in 0 .. Size, InBucket(value, i), i < from PROVE FALSE
  <2>1. i \in Indexes /\ i \in 0 .. (from - 1)
    BY <1>2 DEF Indexes
  <2>2. value <= bounds[i] /\ bounds[i] < value /\ bounds[i] \in Int
    BY <1>2, <2>1 DEF InBucket, Search, Indexes
  <2>3. QED
    BY <2>2
<1>3. ASSUME NEW i \in 0 .. Size, InBucket(value, i), from < i PROVE FALSE
  <2>1. from \in Indexes /\ from \in 0 .. (i - 1) /\ from \in to .. (Size - 1)
    BY <1>3 DEF Indexes
  <2>2. value <= bounds[from] /\ bounds[from] < value /\ bounds[from] \in Int
    BY <1>3, <2>1 DEF InBucket, Search, Indexes
  <2>3. QED
    BY <2>2
<1>4. QED
  BY <1>1, <1>2, <1>3

LEMMA CountOneMore ==
  ASSUME NEW N \in Nat, NEW A, A \subseteq 1 .. N
  PROVE  /\ IsFiniteSet(A) /\ Cardinality(A) \in Nat
         /\ Cardinality(A \cup {N + 1}) = Cardinality(A) + 1
<1>1. IsFiniteSet(A)
  BY FS_Interval, FS_Subset
<1>2. N + 1 \notin A
  OBVIOUS
<1>3. QED
  BY <1>1, <1>2, FS_AddElement, FS_CardinalityType

LEMMA RecordKeepsBuckets ==
  ASSUME Inv, Record
  PROVE  EachInItsBucket'
<1> USE SizeType DEF Inv, TypeOK
<1> DEFINE N == Len(seen)
           Old(i) == {n \in 1 .. Len(seen) : InBucket(seen[n], i)}
           New(i) == {n \in 1 .. Len(seen') : InBucket(seen'[n], i)}
<1>1. N \in Nat /\ Len(seen') = N + 1 /\ seen'[N + 1] = value /\ \A n \in 1 .. N : seen'[n] = seen[n]
  BY DEF Record
<1>2. ASSUME NEW i \in 0 .. Size
      PROVE  counts'[i] = Cardinality(New(i))
  <2>1. Old(i) \subseteq 1 .. N /\ counts[i] = Cardinality(Old(i))
    BY DEF EachInItsBucket
  <2>2. InBucket(value, i) <=> i = from
    BY FoundTheBucket DEF Record
  <2>3. CASE i = from
    <3>1. New(i) = Old(i) \cup {N + 1}
      BY <1>1, <2>2, <2>3
    <3>2. Cardinality(New(i)) = Cardinality(Old(i)) + 1
      BY <3>1, <2>1, <1>1, CountOneMore
    <3>3. counts'[i] = counts[i] + 1
      BY <2>3 DEF Record
    <3>4. QED
      BY <3>2, <3>3, <2>1
  <2>4. CASE i # from
    <3>1. New(i) = Old(i)
      BY <1>1, <2>2, <2>4
    <3>2. counts'[i] = counts[i]
      BY <2>4 DEF Record
    <3>3. QED
      BY <3>1, <3>2, <2>1
  <2>5. QED
    BY <2>3, <2>4
<1>3. bounds' = bounds
  BY DEF Record
<1>4. QED
  BY <1>2, <1>3 DEF EachInItsBucket, InBucket, Record

THEOREM Safety == Spec => []Inv
<1> USE SizeType
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. TypeOK /\ Sorted /\ Search
    BY DEF Init, TypeOK, Search
  <2>2. \A i \in 0 .. Size : {n \in 1 .. Len(seen) : InBucket(seen[n], i)} = {}
    BY DEF Init
  <2>3. EachInItsBucket
    BY <2>2, FS_EmptySet DEF Init, EachInItsBucket
  <2>4. QED
    BY <2>1, <2>3 DEF Inv
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE UNCHANGED vars
    BY <2>1 DEF vars, Inv, TypeOK, Sorted, Search, EachInItsBucket, InBucket, Indexes
  <2>2. ASSUME NEW v \in Int, Observe(v) PROVE Inv'
    <3>1. TypeOK' /\ Sorted' /\ Search'
      BY <2>2 DEF Observe, Inv, TypeOK, Sorted, Search, Indexes
    <3>2. EachInItsBucket'
      BY <2>2 DEF Observe, Inv, EachInItsBucket, InBucket
    <3>3. QED
      BY <3>1, <3>2 DEF Inv
  <2>3. CASE Narrow
    <3>1. TypeOK' /\ Search'
      BY <2>3, NarrowKeepsSearch DEF Narrow, Inv, TypeOK
    <3>2. Sorted' /\ EachInItsBucket'
      BY <2>3 DEF Narrow, Inv, Sorted, EachInItsBucket, InBucket
    <3>3. QED
      BY <3>1, <3>2 DEF Inv
  <2>4. CASE Record
    <3>1. TypeOK' /\ Sorted' /\ Search'
      BY <2>4 DEF Record, Inv, TypeOK, Sorted, Search
    <3>2. EachInItsBucket'
      BY <2>4, RecordKeepsBuckets
    <3>3. QED
      BY <3>1, <3>2 DEF Inv
  <2>5. QED
    BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec

(* A narrowing step leaves less to search, so the search ends. *)
THEOREM NarrowShrinks ==
  ASSUME Inv, Narrow
  PROVE  to' - from' < to - from /\ to' - from' \in Nat
<1> USE SizeType DEF Inv, TypeOK
<1>1. from < to
  BY DEF Narrow, Search
<1>2. Middle \in from .. (to - 1)
  BY <1>1, MiddleInside
<1>3. from' <= to' /\ from' \in 0 .. Size /\ to' \in 0 .. Size
  <2>1. from' \in 0 .. Size /\ to' \in 0 .. Size /\ Search'
    BY NarrowKeepsSearch
  <2>2. searching'
    BY DEF Narrow
  <2>3. QED
    BY <2>1, <2>2 DEF Search
<1>4. CASE IsLast
  <2>1. from' = to'
    BY <1>4 DEF Narrow
  <2>2. to' - from' = 0
    BY <2>1, <1>3
  <2>3. QED
    BY <2>2, <1>1
<1>5. CASE ~IsLast
  <2>1. from' = Left /\ to' = Right
    BY <1>5 DEF Narrow
  <2>2. CASE value <= bounds[Middle]
    BY <2>1, <2>2, <1>2, <1>1, <1>3 DEF Left, Right
  <2>3. CASE ~(value <= bounds[Middle])
    <3>1. from' = Middle /\ to' = to
      BY <2>1, <2>3 DEF Left, Right
    <3>2. Middle # from
      BY <1>1, <1>5, <2>3, MiddleIsFromWhenLast DEF IsLast, Left, Right
    <3>3. QED
      BY <3>1, <3>2, <1>2, <1>3
  <2>4. QED
    BY <2>2, <2>3
<1>6. QED
  BY <1>4, <1>5

LEMMA CumulatedDef ==
  /\ Cumulated[0] = counts[0]
  /\ \A i \in Nat : Cumulated[i + 1] = Cumulated[i] + counts[i + 1]
<1> DEFINE Step(before, i) == before + counts[i]
<1> HIDE DEF Step
<1>1. Cumulated = [i \in Nat |-> IF i = 0 THEN counts[0] ELSE Step(Cumulated[i - 1], i)]
  <2>1. NatInductiveDefHypothesis(Cumulated, counts[0], Step)
    BY DEF Cumulated, NatInductiveDefHypothesis, Step
  <2>2. QED
    BY <2>1, NatInductiveDef DEF NatInductiveDefConclusion
<1>2. Cumulated[0] = counts[0]
  BY <1>1
<1>3. ASSUME NEW i \in Nat PROVE Cumulated[i + 1] = Cumulated[i] + counts[i + 1]
  <2>1. i + 1 \in Nat /\ i + 1 # 0 /\ (i + 1) - 1 = i
    OBVIOUS
  <2>2. QED
    BY <1>1, <2>1 DEF Step
<1>4. QED
  BY <1>2, <1>3

(* What a read promises: each bucket counts what is at most its boundary. *)
THEOREM Buckets == Inv => CountsUpToTheBoundary
<1> SUFFICES ASSUME Inv PROVE CountsUpToTheBoundary
  OBVIOUS
<1> USE SizeType DEF Inv, TypeOK
<1> DEFINE Upto(i) == {n \in 1 .. Len(seen) : seen[n] <= bounds[i]}
           At(i) == {n \in 1 .. Len(seen) : InBucket(seen[n], i)}
           P(i) == i \in Indexes => Cumulated[i] = Cardinality(Upto(i))
<1>1. Len(seen) \in Nat /\ \A n \in 1 .. Len(seen) : seen[n] \in Int
  OBVIOUS
<1>2. \A i \in 0 .. Size : counts[i] = Cardinality(At(i))
  BY DEF EachInItsBucket
<1>3. P(0)
  <2> SUFFICES ASSUME 0 \in Indexes PROVE Cumulated[0] = Cardinality(Upto(0))
    OBVIOUS
  <2>1. Upto(0) = At(0)
    BY <1>1 DEF InBucket, Indexes
  <2>2. QED
    BY <2>1, <1>2, CumulatedDef
<1>4. ASSUME NEW i \in Nat, P(i) PROVE P(i + 1)
  <2> SUFFICES ASSUME i + 1 \in Indexes PROVE Cumulated[i + 1] = Cardinality(Upto(i + 1))
    OBVIOUS
  <2>1. i \in Indexes /\ i + 1 \in 0 .. Size /\ i + 1 < Size
    BY DEF Indexes
  <2>2. bounds[i] \in Int /\ bounds[i + 1] \in Int /\ \A j \in 0 .. i : bounds[j] \in Int /\ bounds[j] <= bounds[i]
    BY <2>1 DEF Sorted, Indexes
  <2>3. bounds[i] <= bounds[i + 1]
    BY <2>1 DEF Sorted
  <2>4. ASSUME NEW n \in 1 .. Len(seen)
        PROVE  InBucket(seen[n], i + 1) <=> seen[n] <= bounds[i + 1] /\ ~(seen[n] <= bounds[i])
    <3>1. i \in 0 .. ((i + 1) - 1) /\ (0 .. ((i + 1) - 1)) = 0 .. i
      OBVIOUS
    <3>2. QED
      BY <3>1, <2>1, <2>2, <1>1 DEF InBucket
  <2>5. Upto(i + 1) = Upto(i) \cup At(i + 1) /\ Upto(i) \cap At(i + 1) = {}
    BY <2>2, <2>3, <2>4, <1>1
  <2>6. IsFiniteSet(Upto(i)) /\ IsFiniteSet(At(i + 1))
    BY <1>1, FS_Interval, FS_Subset
  <2>7. Cardinality(Upto(i + 1)) = Cardinality(Upto(i)) + Cardinality(At(i + 1))
    BY <2>5, <2>6, FS_Union, FS_EmptySet, FS_CardinalityType
  <2>8. QED
    BY <2>1, <2>7, <1>2, <1>4, CumulatedDef
<1>5. \A i \in Nat : P(i)
  <2> HIDE DEF P
  <2>1. QED
    BY <1>3, <1>4, NatInduction, Isa
<1>6. QED
  BY <1>5 DEF CountsUpToTheBoundary, Indexes

THEOREM Spec => []CountsUpToTheBoundary
  BY Safety, Buckets, PTL
=============================================================================
