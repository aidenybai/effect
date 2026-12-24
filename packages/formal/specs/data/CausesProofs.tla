---------------------------- MODULE CausesProofs ----------------------------
EXTENDS Causes, FoldsProofs, SequenceTheorems, TLAPS

LEMMA DedupeFold ==
  ASSUME NEW s
  PROVE  Dedupe(s) = Fold(Add, <<>>, s)
  BY DEF Dedupe, Fold, Folded

LEMMA CollectedFold ==
  ASSUME NEW exits
  PROVE  Collected(exits) = Fold(Collect, <<>>, exits)
  BY DEF Collected, Fold, Folded

-----------------------------------------------------------------------------
(* combine removes repeated reasons, and is associative *)

LEMMA ElementsAppend ==
  ASSUME NEW A, NEW s \in Seq(A), NEW x \in A
  PROVE  Elements(Append(s, x)) = Elements(s) \cup {x}
<1>1. /\ Len(s) \in Nat /\ Len(Append(s, x)) = Len(s) + 1
      /\ \A i \in 1..Len(s) : Append(s, x)[i] = s[i]
      /\ Append(s, x)[Len(s) + 1] = x
  OBVIOUS
<1>2. 1..(Len(s) + 1) = 1..Len(s) \cup {Len(s) + 1}
  BY <1>1
<1> QED BY <1>1, <1>2 DEF Elements

LEMMA ElementsEmpty == Elements(<<>>) = {}
  BY DEF Elements

LEMMA ElementsConcat ==
  ASSUME NEW A, NEW s \in Seq(A), NEW t \in Seq(A)
  PROVE  Elements(s \o t) = Elements(s) \cup Elements(t)
<1>1. s \o t \in Seq(A)
  OBVIOUS
<1>2. \A u \in Seq(A) : Elements(u) = Range(u)
  BY RangeEquality, Isa DEF Elements
<1> QED BY <1>1, <1>2, RangeConcatenation

LEMMA AddTypes ==
  ASSUME NEW A, NEW out \in Seq(A), NEW x \in A
  PROVE  Add(out, x) \in Seq(A) /\ Elements(Add(out, x)) = Elements(out) \cup {x}
BY ElementsAppend DEF Add

LEMMA FoldAddTypes ==
  ASSUME NEW A, NEW out \in Seq(A), NEW s \in Seq(A)
  PROVE  Fold(Add, out, s) \in Seq(A) /\ Elements(Fold(Add, out, s)) = Elements(out) \cup Elements(s)
<1> DEFINE P(t) == Fold(Add, out, t) \in Seq(A) /\ Elements(Fold(Add, out, t)) = Elements(out) \cup Elements(t)
<1>1. P(<<>>)
  <2>1. Fold(Add, out, <<>>) = out
    BY FoldEmpty, Isa
  <2> QED BY <2>1, ElementsEmpty
<1>2. ASSUME NEW t \in Seq(A), NEW x \in A, P(t) PROVE P(Append(t, x))
  <2>1. Fold(Add, out, Append(t, x)) = Add(Fold(Add, out, t), x)
    BY FoldAppend, Isa
  <2>2. Elements(Append(t, x)) = Elements(t) \cup {x}
    BY ElementsAppend
  <2> QED BY <1>2, <2>1, <2>2, AddTypes
<1> HIDE DEF P
<1>3. \A t \in Seq(A) : P(t)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

LEMMA DedupeTypes ==
  ASSUME NEW A, NEW s \in Seq(A)
  PROVE  Dedupe(s) \in Seq(A) /\ Elements(Dedupe(s)) = Elements(s)
<1>1. <<>> \in Seq(A)
  OBVIOUS
<1> QED BY DedupeFold, <1>1, FoldAddTypes, ElementsEmpty

LEMMA FoldConcat ==
  ASSUME NEW A, NEW out, NEW s \in Seq(A), NEW t \in Seq(A)
  PROVE  Fold(Add, out, s \o t) = Fold(Add, Fold(Add, out, s), t)
<1> DEFINE P(u) == Fold(Add, out, s \o u) = Fold(Add, Fold(Add, out, s), u)
<1>1. P(<<>>)
  <2>1. s \o <<>> = s
    OBVIOUS
  <2>2. Fold(Add, Fold(Add, out, s), <<>>) = Fold(Add, out, s)
    BY FoldEmpty, Isa
  <2> QED BY <2>1, <2>2
<1>2. ASSUME NEW u \in Seq(A), NEW x \in A, P(u) PROVE P(Append(u, x))
  <2>1. s \o Append(u, x) = Append(s \o u, x) /\ s \o u \in Seq(A)
    OBVIOUS
  <2>2. Fold(Add, out, Append(s \o u, x)) = Add(Fold(Add, out, s \o u), x)
    BY <2>1, FoldAppend, Isa
  <2>3. Fold(Add, Fold(Add, out, s), Append(u, x)) = Add(Fold(Add, Fold(Add, out, s), u), x)
    BY FoldAppend, Isa
  <2> QED BY <1>2, <2>1, <2>2, <2>3
<1> HIDE DEF P
<1>3. \A u \in Seq(A) : P(u)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

(* Removing the repeats of the second part first changes nothing *)
LEMMA FoldDedupe ==
  ASSUME NEW A, NEW out \in Seq(A), NEW s \in Seq(A)
  PROVE  Fold(Add, out, Dedupe(s)) = Fold(Add, out, s)
<1> DEFINE P(t) == Fold(Add, out, Dedupe(t)) = Fold(Add, out, t)
<1>1. P(<<>>)
  <2>1. Dedupe(<<>>) = <<>>
    BY DedupeFold, FoldEmpty, Isa
  <2> QED BY <2>1
<1>2. ASSUME NEW t \in Seq(A), NEW x \in A, P(t) PROVE P(Append(t, x))
  <2>1. Dedupe(Append(t, x)) = Add(Dedupe(t), x)
    BY DedupeFold, FoldAppend, Isa
  <2>2. Dedupe(t) \in Seq(A) /\ Elements(Dedupe(t)) = Elements(t)
    BY DedupeTypes
  <2>3. Fold(Add, out, Append(t, x)) = Add(Fold(Add, out, t), x)
    BY FoldAppend, Isa
  <2>4. CASE x \in Elements(Dedupe(t))
    <3>1. x \in Elements(Fold(Add, out, t))
      BY <2>2, <2>4, FoldAddTypes
    <3> QED BY <1>2, <2>1, <2>3, <2>4, <3>1 DEF Add
  <2>5. CASE x \notin Elements(Dedupe(t))
    <3>1. Fold(Add, out, Append(Dedupe(t), x)) = Add(Fold(Add, out, Dedupe(t)), x)
      BY <2>2, FoldAppend, Isa
    <3> QED BY <1>2, <2>1, <2>3, <2>5, <3>1 DEF Add
  <2> QED BY <2>4, <2>5
<1> HIDE DEF P
<1>3. \A t \in Seq(A) : P(t)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

LEMMA DedupeConcat ==
  ASSUME NEW A, NEW s \in Seq(A), NEW t \in Seq(A)
  PROVE  /\ Dedupe(Dedupe(s) \o t) = Dedupe(s \o t)
         /\ Dedupe(s \o Dedupe(t)) = Dedupe(s \o t)
<1>1. <<>> \in Seq(A) /\ Dedupe(s) \in Seq(A) /\ Dedupe(t) \in Seq(A)
  BY DedupeTypes
<1>2. Dedupe(s \o t) = Fold(Add, Dedupe(s), t)
  BY DedupeFold, <1>1, FoldConcat
<1>3. Dedupe(Dedupe(s) \o t) = Fold(Add, Fold(Add, <<>>, Dedupe(s)), t)
  BY DedupeFold, <1>1, FoldConcat
<1>4. Fold(Add, <<>>, Dedupe(s)) = Dedupe(s)
  BY DedupeFold, <1>1, FoldDedupe
<1>5. Dedupe(s \o Dedupe(t)) = Fold(Add, Dedupe(s), Dedupe(t))
  BY DedupeFold, <1>1, FoldConcat
<1>6. Fold(Add, Dedupe(s), Dedupe(t)) = Fold(Add, Dedupe(s), t)
  BY <1>1, FoldDedupe
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6

LEMMA DedupeNotEmpty ==
  ASSUME NEW A, NEW s \in Seq(A), s # <<>>
  PROVE  Dedupe(s) # <<>>
<1>1. s[1] \in Elements(s)
  BY EmptySeq DEF Elements
<1> QED BY <1>1, DedupeTypes, ElementsEmpty

THEOREM CombineIsMonoid ==
  ASSUME NEW a \in Causes, NEW b \in Causes, NEW c \in Causes
  PROVE  /\ Combine(a, b) \in Causes
         /\ Combine(<<>>, a) = a
         /\ Combine(a, <<>>) = a
         /\ Combine(Combine(a, b), c) = Combine(a, Combine(b, c))
<1>1. a \o b \in Seq(Reason) /\ b \o c \in Seq(Reason)
  BY DEF Causes
<1>2. Combine(a, b) \in Causes
  BY <1>1, DedupeTypes DEF Combine, Causes
<1>3. ASSUME a # <<>>, b # <<>>, c # <<>>
      PROVE  Combine(Combine(a, b), c) = Combine(a, Combine(b, c))
  <2>1. a \o b # <<>> /\ b \o c # <<>> /\ (a \o b) \o c = a \o (b \o c)
    BY <1>3 DEF Causes
  <2>2. Dedupe(a \o b) # <<>> /\ Dedupe(b \o c) # <<>>
    BY <1>1, <2>1, DedupeNotEmpty
  <2>3. Dedupe(Dedupe(a \o b) \o c) = Dedupe((a \o b) \o c)
    BY <1>1, DedupeConcat DEF Causes
  <2>4. Dedupe(a \o Dedupe(b \o c)) = Dedupe(a \o (b \o c))
    BY <1>1, DedupeConcat DEF Causes
  <2> QED BY <1>3, <2>1, <2>2, <2>3, <2>4 DEF Combine
<1>4. \A s : Combine(<<>>, s) = s /\ Combine(s, <<>>) = s
  BY DEF Combine
<1> QED BY <1>2, <1>3, <1>4

THEOREM CombineElements ==
  ASSUME NEW a \in Causes, NEW b \in Causes
  PROVE  Elements(Combine(a, b)) = Elements(a) \cup Elements(b)
<1>1. CASE a = <<>> \/ b = <<>>
  BY <1>1, ElementsEmpty DEF Combine
<1>2. CASE a # <<>> /\ b # <<>>
  <2>1. a \o b \in Seq(Reason) /\ Elements(a \o b) = Elements(a) \cup Elements(b)
    BY ElementsConcat DEF Causes
  <2> QED BY <1>2, <2>1, DedupeTypes DEF Combine
<1> QED BY <1>1, <1>2

(* A cause that was combined has no repeats, so combining it with itself or *)
(* with a part of it gives the same cause                                  *)
Distinct(s) == \A i, j \in 1..Len(s) : s[i] = s[j] => i = j

LEMMA DedupeDistinct ==
  ASSUME NEW A, NEW s \in Seq(A)
  PROVE  Distinct(Dedupe(s))
<1> DEFINE P(t) == Distinct(Dedupe(t))
<1>1. P(<<>>)
  <2>1. Dedupe(<<>>) = <<>>
    BY DedupeFold, FoldEmpty, Isa
  <2> QED BY <2>1 DEF Distinct
<1>2. ASSUME NEW t \in Seq(A), NEW x \in A, P(t) PROVE P(Append(t, x))
  <2>1. Dedupe(Append(t, x)) = Add(Dedupe(t), x)
    BY DedupeFold, FoldAppend, Isa
  <2>2. Dedupe(t) \in Seq(A)
    BY DedupeTypes
  <2>3. ASSUME x \notin Elements(Dedupe(t)) PROVE Distinct(Append(Dedupe(t), x))
    <3> DEFINE d == Dedupe(t)
    <3>1. /\ Len(d) \in Nat /\ Len(Append(d, x)) = Len(d) + 1
          /\ \A i \in 1..Len(d) : Append(d, x)[i] = d[i] /\ d[i] # x
          /\ Append(d, x)[Len(d) + 1] = x
      BY <2>2, <2>3 DEF Elements
    <3>2. \A i, j \in 1..Len(d) : d[i] = d[j] => i = j
      BY <1>2 DEF Distinct
    <3>3. \A i \in 1..(Len(d) + 1) : i \in 1..Len(d) \/ i = Len(d) + 1
      BY <3>1
    <3> HIDE DEF d
    <3>4. Distinct(Append(d, x))
      BY <3>1, <3>2, <3>3 DEF Distinct
    <3> QED BY <3>4 DEF d
  <2> QED BY <1>2, <2>1, <2>3 DEF Add
<1> HIDE DEF P
<1>3. \A t \in Seq(A) : P(t)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

LEMMA FoldKnown ==
  ASSUME NEW A, NEW out \in Seq(A), NEW s \in Seq(A), Elements(s) \subseteq Elements(out)
  PROVE  Fold(Add, out, s) = out
<1> DEFINE P(t) == Elements(t) \subseteq Elements(out) => Fold(Add, out, t) = out
<1>1. P(<<>>)
  BY FoldEmpty, Isa
<1>2. ASSUME NEW t \in Seq(A), NEW x \in A, P(t) PROVE P(Append(t, x))
  <2>1. Fold(Add, out, Append(t, x)) = Add(Fold(Add, out, t), x)
    BY FoldAppend, Isa
  <2> QED BY <1>2, <2>1, ElementsAppend DEF Add
<1> HIDE DEF P
<1>3. \A t \in Seq(A) : P(t)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

LEMMA DistinctDedupe ==
  ASSUME NEW A, NEW s \in Seq(A), Distinct(s)
  PROVE  Dedupe(s) = s
<1> DEFINE P(t) == Distinct(t) => Dedupe(t) = t
<1>1. P(<<>>)
  BY DedupeFold, FoldEmpty, Isa
<1>2. ASSUME NEW t \in Seq(A), NEW x \in A, P(t) PROVE P(Append(t, x))
  <2> SUFFICES ASSUME Distinct(Append(t, x)) PROVE Dedupe(Append(t, x)) = Append(t, x)
    OBVIOUS
  <2>1. Dedupe(Append(t, x)) = Add(Dedupe(t), x)
    BY DedupeFold, FoldAppend, Isa
  <2>2. /\ Len(t) \in Nat /\ Len(Append(t, x)) = Len(t) + 1
        /\ \A i \in 1..Len(t) : Append(t, x)[i] = t[i]
        /\ Append(t, x)[Len(t) + 1] = x
    OBVIOUS
  <2>3. \A i \in 1..Len(t) : i \in 1..(Len(t) + 1) /\ i # Len(t) + 1 /\ Len(t) + 1 \in 1..(Len(t) + 1)
    BY <2>2
  <2>4. Distinct(t) /\ x \notin Elements(t)
    BY <2>2, <2>3 DEF Distinct, Elements
  <2> QED BY <1>2, <2>1, <2>4 DEF Add
<1> HIDE DEF P
<1>3. \A t \in Seq(A) : P(t)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

THEOREM CombineIsIdempotent ==
  ASSUME NEW a \in Causes, NEW b \in Causes, a # <<>>, b # <<>>
  PROVE  /\ Distinct(Combine(a, b))
         /\ Distinct(a) /\ Elements(b) \subseteq Elements(a) => Combine(a, b) = a
<1>1. a \o b \in Seq(Reason) /\ <<>> \in Seq(Reason) /\ a \in Seq(Reason) /\ b \in Seq(Reason)
  BY DEF Causes
<1>2. Combine(a, b) = Dedupe(a \o b)
  BY DEF Combine
<1>3. Dedupe(a \o b) = Fold(Add, Dedupe(a), b)
  BY DedupeFold, <1>1, FoldConcat
<1>4. Distinct(Dedupe(a \o b))
  BY <1>1, DedupeDistinct
<1>5. Distinct(a) => Dedupe(a) = a
  BY <1>1, DistinctDedupe
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, FoldKnown

-----------------------------------------------------------------------------
(* What reads a combined cause *)

LEMMA HasElements ==
  ASSUME NEW s, NEW tag
  PROVE  Has(s, tag) <=> \E r \in Elements(s) : r.tag = tag
  BY DEF Has, Elements

THEOREM CombineHas ==
  ASSUME NEW a \in Causes, NEW b \in Causes, NEW tag
  PROVE  /\ Has(Combine(a, b), tag) <=> Has(a, tag) \/ Has(b, tag)
         /\ Interruptors(Combine(a, b)) = Interruptors(a) \cup Interruptors(b)
<1>1. Elements(Combine(a, b)) = Elements(a) \cup Elements(b)
  BY CombineElements
<1>2. Has(Combine(a, b), tag) <=> Has(a, tag) \/ Has(b, tag)
  BY <1>1, HasElements
<1>3. Interruptors(Combine(a, b)) = Interruptors(a) \cup Interruptors(b)
  BY <1>1 DEF Interruptors
<1> QED BY <1>2, <1>3

IsFirst(s, tag, i) == i \in 1..Len(s) /\ s[i].tag = tag /\ \A j \in 1..(i - 1) : s[j].tag # tag

LEMMA FirstUnique ==
  ASSUME NEW s, NEW tag, NEW i, IsFirst(s, tag, i), Len(s) \in Nat
  PROVE  First(s, tag) = s[i]
<1>1. \A k : IsFirst(s, tag, k) => k = i
  <2> SUFFICES ASSUME NEW k, IsFirst(s, tag, k) PROVE k = i
    OBVIOUS
  <2>1. k \in Int /\ i \in Int /\ 1 <= k /\ 1 <= i
    BY DEF IsFirst
  <2>2. ~(k < i) /\ ~(i < k)
    BY <2>1 DEF IsFirst
  <2> QED BY <2>1, <2>2
<1> DEFINE m == CHOOSE k \in 1..Len(s) : s[k].tag = tag /\ \A j \in 1..(k - 1) : s[j].tag # tag
<1>2. IsFirst(s, tag, m)
  BY DEF IsFirst
<1>3. m = i
  BY <1>1, <1>2
<1> QED BY <1>3 DEF First

LEMMA FirstExists ==
  ASSUME NEW A, NEW s \in Seq(A), NEW tag, Has(s, tag)
  PROVE  \E i : IsFirst(s, tag, i)
<1> DEFINE Q(n) == n \in 1..Len(s) /\ s[n].tag = tag
<1>1. Len(s) \in Nat
  OBVIOUS
<1>2. \E n \in Nat : Q(n)
  BY <1>1 DEF Has
<1> HIDE DEF Q
<1>3. PICK n \in Nat : Q(n) /\ \A m \in 0..(n - 1) : ~Q(m)
  BY <1>2, SmallestNatural, Isa
<1>4. IsFirst(s, tag, n)
  BY <1>1, <1>3 DEF Q, IsFirst
<1> QED BY <1>4

(* The first reason of a kind stays the first one *)
LEMMA FirstAdd ==
  ASSUME NEW A, NEW s \in Seq(A), NEW x \in A, NEW tag
  PROVE  /\ Has(s, tag) => First(Add(s, x), tag) = First(s, tag)
         /\ ~Has(s, tag) /\ x.tag = tag => First(Add(s, x), tag) = x
<1> DEFINE t == Append(s, x)
<1>1. /\ Len(s) \in Nat /\ Len(t) = Len(s) + 1
      /\ \A i \in 1..Len(s) : t[i] = s[i]
      /\ t[Len(s) + 1] = x
  OBVIOUS
<1> HIDE DEF t
<1>2. ASSUME Has(s, tag) PROVE First(t, tag) = First(s, tag)
  <2>1. PICK i : IsFirst(s, tag, i)
    BY <1>2, FirstExists
  <2>2. i \in 1..Len(s) /\ i \in 1..Len(t) /\ t[i] = s[i] /\ \A j \in 1..(i - 1) : t[j] = s[j]
    BY <1>1, <2>1 DEF IsFirst
  <2>3. IsFirst(t, tag, i)
    BY <2>1, <2>2 DEF IsFirst
  <2> QED BY <1>1, <2>1, <2>2, <2>3, FirstUnique
<1>3. ASSUME ~Has(s, tag), x.tag = tag PROVE x \notin Elements(s) /\ First(t, tag) = x
  <2>1. \A i \in 1..Len(s) : t[i].tag # tag
    BY <1>1, <1>3 DEF Has
  <2>2. Len(s) + 1 \in 1..Len(t) /\ 1..((Len(s) + 1) - 1) = 1..Len(s)
    BY <1>1
  <2>3. IsFirst(t, tag, Len(s) + 1)
    BY <1>1, <1>3, <2>1, <2>2 DEF IsFirst
  <2> QED BY <1>1, <1>3, <2>3, FirstUnique, HasElements
<1> QED BY <1>2, <1>3 DEF Add, t

LEMMA HasAppend ==
  ASSUME NEW A, NEW s \in Seq(A), NEW x \in A, NEW tag
  PROVE  Has(Append(s, x), tag) <=> Has(s, tag) \/ x.tag = tag
  BY ElementsAppend, HasElements

LEMMA FirstAppend ==
  ASSUME NEW A, NEW s \in Seq(A), NEW x \in A, NEW tag
  PROVE  /\ Has(s, tag) => First(Append(s, x), tag) = First(s, tag)
         /\ ~Has(s, tag) /\ x.tag = tag => First(Append(s, x), tag) = x
<1> DEFINE t == Append(s, x)
<1>1. /\ Len(s) \in Nat /\ Len(t) = Len(s) + 1
      /\ \A i \in 1..Len(s) : t[i] = s[i]
      /\ t[Len(s) + 1] = x
  OBVIOUS
<1>2. ASSUME ~Has(s, tag), x.tag = tag PROVE x \notin Elements(s)
  BY <1>2, HasElements
<1>3. ASSUME Has(s, tag) PROVE First(t, tag) = First(s, tag)
  <2>1. PICK i : IsFirst(s, tag, i)
    BY <1>3, FirstExists
  <2> HIDE DEF t
  <2>2. i \in 1..Len(s) /\ i \in 1..Len(t) /\ t[i] = s[i] /\ \A j \in 1..(i - 1) : t[j] = s[j]
    BY <1>1, <2>1 DEF IsFirst
  <2>3. IsFirst(t, tag, i)
    BY <2>1, <2>2 DEF IsFirst
  <2> QED BY <1>1, <2>1, <2>2, <2>3, FirstUnique
<1> QED BY <1>2, <1>3, FirstAdd DEF Add

LEMMA FirstFold ==
  ASSUME NEW A, NEW out \in Seq(A), NEW s \in Seq(A), NEW tag
  PROVE  /\ Has(out, tag) => First(Fold(Add, out, s), tag) = First(out, tag)
         /\ ~Has(out, tag) /\ Has(s, tag) => First(Fold(Add, out, s), tag) = First(s, tag)
<1> DEFINE P(t) == /\ Has(out, tag) => First(Fold(Add, out, t), tag) = First(out, tag)
                   /\ ~Has(out, tag) /\ Has(t, tag) => First(Fold(Add, out, t), tag) = First(t, tag)
<1>1. P(<<>>)
  <2>1. Fold(Add, out, <<>>) = out
    BY FoldEmpty, Isa
  <2>2. ~Has(<<>>, tag)
    BY DEF Has
  <2> QED BY <2>1, <2>2
<1>2. ASSUME NEW t \in Seq(A), NEW x \in A, P(t) PROVE P(Append(t, x))
  <2> DEFINE u == Fold(Add, out, t)
  <2>1. Fold(Add, out, Append(t, x)) = Add(u, x)
    BY FoldAppend, Isa
  <2>2. u \in Seq(A) /\ Elements(u) = Elements(out) \cup Elements(t)
    BY FoldAddTypes
  <2>3. Has(u, tag) <=> Has(out, tag) \/ Has(t, tag)
    BY <2>2, HasElements
  <2>4. Has(Append(t, x), tag) <=> Has(t, tag) \/ x.tag = tag
    BY HasAppend
  <2>5. (Has(u, tag) => First(Add(u, x), tag) = First(u, tag))
        /\ (~Has(u, tag) /\ x.tag = tag => First(Add(u, x), tag) = x)
    BY <2>2, FirstAdd
  <2>6. (Has(t, tag) => First(Append(t, x), tag) = First(t, tag))
        /\ (~Has(t, tag) /\ x.tag = tag => First(Append(t, x), tag) = x)
    BY FirstAppend
  <2>7. /\ Has(out, tag) => First(u, tag) = First(out, tag)
        /\ ~Has(out, tag) /\ Has(t, tag) => First(u, tag) = First(t, tag)
    BY <1>2
  <2> HIDE DEF u
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7
<1> HIDE DEF P
<1>3. \A t \in Seq(A) : P(t)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

THEOREM CombineFirst ==
  ASSUME NEW a \in Causes, NEW b \in Causes, NEW tag
  PROVE  /\ Has(a, tag) => First(Combine(a, b), tag) = First(a, tag)
         /\ ~Has(a, tag) /\ Has(b, tag) => First(Combine(a, b), tag) = First(b, tag)
<1>1. ~Has(<<>>, tag)
  BY DEF Has
<1>2. CASE a = <<>> \/ b = <<>>
  BY <1>1, <1>2 DEF Combine
<1>3. CASE a # <<>> /\ b # <<>>
  <2>1. a \in Seq(Reason) /\ b \in Seq(Reason) /\ <<>> \in Seq(Reason)
    BY DEF Causes
  <2>2. Combine(a, b) = Fold(Add, Dedupe(a), b)
    BY DedupeFold, <1>3, <2>1, FoldConcat DEF Combine
  <2>3. Dedupe(a) \in Seq(Reason) /\ Elements(Dedupe(a)) = Elements(a)
    BY <2>1, DedupeTypes
  <2>4. Has(Dedupe(a), tag) <=> Has(a, tag)
    BY <2>3, HasElements
  <2>5. Has(a, tag) => First(Dedupe(a), tag) = First(a, tag)
    BY DedupeFold, <1>1, <2>1, FirstFold
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, FirstFold
<1> QED BY <1>2, <1>3

(* squash prefers a typed error of either side, then a defect *)
THEOREM CombineSquash ==
  ASSUME NEW a \in Causes, NEW b \in Causes, a # <<>>, b # <<>>
  PROVE  Squash(Combine(a, b)) =
           IF Has(a, "Fail") THEN Squash(a)
           ELSE IF Has(b, "Fail") THEN Squash(b)
           ELSE IF Has(a, "Die") THEN Squash(a) ELSE Squash(b)
<1>1. Combine(a, b) # <<>>
  <2>1. a[1] \in Elements(a)
    BY EmptySeq DEF Causes, Elements
  <2> QED BY <2>1, CombineElements, ElementsEmpty
<1> QED BY <1>1, CombineHas, CombineFirst DEF Squash

-----------------------------------------------------------------------------
(* map *)

LEMMA MapTypes ==
  ASSUME NEW a \in Causes, NEW f \in [Value -> Value]
  PROVE  /\ MapCause(a, f) \in Causes /\ Len(MapCause(a, f)) = Len(a)
         /\ \A i \in 1..Len(a) : MapCause(a, f)[i] = MapReason(a[i], f) /\ a[i] \in Reason
<1>1. Len(a) \in Nat /\ \A i \in 1..Len(a) : a[i] \in Reason
  BY DEF Causes
<1>2. \A r \in Reason : MapReason(r, f) \in Reason
  BY DEF Reason, MapReason
<1>3. MapCause(a, f) \in Seq(Reason)
  <2> DEFINE e(i) == MapReason(a[i], f)
  <2>1. \A i \in 1..Len(a) : e(i) \in Reason
    BY <1>1, <1>2
  <2>2. [i \in 1..Len(a) |-> e(i)] \in Seq(Reason)
    BY <1>1, <2>1, IsASeq, Isa
  <2> QED BY <2>2 DEF MapCause
<1>4. Len(MapCause(a, f)) = Len(a)
  BY <1>1, <1>3 DEF MapCause
<1> QED BY <1>1, <1>3, <1>4 DEF MapCause, Causes

LEMMA MapReasonFunctor ==
  ASSUME NEW r \in Reason, NEW f \in [Value -> Value], NEW g \in [Value -> Value]
  PROVE  /\ MapReason(r, [v \in Value |-> v]) = r
         /\ MapReason(MapReason(r, f), g) = MapReason(r, [v \in Value |-> g[f[v]]])
         /\ MapReason(r, f).tag = r.tag /\ (r.tag # "Fail" => MapReason(r, f) = r)
  BY DEF Reason, MapReason

THEOREM MapIsFunctor ==
  ASSUME NEW a \in Causes, NEW f \in [Value -> Value], NEW g \in [Value -> Value]
  PROVE  /\ MapCause(a, [v \in Value |-> v]) = a
         /\ MapCause(MapCause(a, f), g) = MapCause(a, [v \in Value |-> g[f[v]]])
<1> DEFINE id == [v \in Value |-> v]
           h == [v \in Value |-> g[f[v]]]
<1>1. id \in [Value -> Value] /\ h \in [Value -> Value]
  OBVIOUS
<1>2. /\ \A r \in Reason : MapReason(r, id) = r
      /\ \A r \in Reason : MapReason(MapReason(r, f), g) = MapReason(r, h)
  BY MapReasonFunctor
<1> HIDE DEF id, h
<1>3. MapCause(a, id) = a
  <2>1. /\ MapCause(a, id) \in Causes /\ Len(MapCause(a, id)) = Len(a)
        /\ \A i \in 1..Len(a) : MapCause(a, id)[i] = MapReason(a[i], id) /\ a[i] \in Reason
    BY <1>1, MapTypes
  <2> QED BY <1>2, <2>1, SeqEqual DEF Causes
<1>4. MapCause(MapCause(a, f), g) = MapCause(a, h)
  <2> DEFINE b == MapCause(a, f)
  <2>1. /\ b \in Causes /\ Len(b) = Len(a)
        /\ \A i \in 1..Len(a) : b[i] = MapReason(a[i], f) /\ a[i] \in Reason
    BY MapTypes
  <2> HIDE DEF b
  <2>2. /\ MapCause(b, g) \in Causes /\ Len(MapCause(b, g)) = Len(b)
        /\ \A i \in 1..Len(b) : MapCause(b, g)[i] = MapReason(b[i], g)
    BY <2>1, MapTypes
  <2>3. /\ MapCause(a, h) \in Causes /\ Len(MapCause(a, h)) = Len(a)
        /\ \A i \in 1..Len(a) : MapCause(a, h)[i] = MapReason(a[i], h)
    BY <1>1, MapTypes
  <2>4. \A i \in 1..Len(a) : MapCause(b, g)[i] = MapCause(a, h)[i]
    BY <1>2, <2>1, <2>2, <2>3
  <2>5. MapCause(b, g) = MapCause(a, h)
    BY <2>1, <2>2, <2>3, <2>4, SeqEqual DEF Causes
  <2> QED BY <2>5 DEF b
<1> QED BY <1>3, <1>4 DEF id, h

LEMMA MapElements ==
  ASSUME NEW a \in Causes, NEW f \in [Value -> Value]
  PROVE  Elements(MapCause(a, f)) = {MapReason(r, f) : r \in Elements(a)}
  BY MapTypes DEF Elements

(* Mapping before or after combining gives the same reasons *)
THEOREM MapCombine ==
  ASSUME NEW a \in Causes, NEW b \in Causes, NEW f \in [Value -> Value]
  PROVE  /\ Elements(MapCause(Combine(a, b), f)) = Elements(Combine(MapCause(a, f), MapCause(b, f)))
         /\ \A tag \in {"Fail", "Die", "Interrupt"} : Has(MapCause(a, f), tag) <=> Has(a, tag)
         /\ Interruptors(MapCause(a, f)) = Interruptors(a)
<1>1. Combine(a, b) \in Causes /\ MapCause(a, f) \in Causes /\ MapCause(b, f) \in Causes
  BY CombineIsMonoid, MapTypes
<1>2. Elements(MapCause(Combine(a, b), f)) = {MapReason(r, f) : r \in Elements(a) \cup Elements(b)}
  BY <1>1, MapElements, CombineElements
<1>3. Elements(Combine(MapCause(a, f), MapCause(b, f)))
        = {MapReason(r, f) : r \in Elements(a)} \cup {MapReason(r, f) : r \in Elements(b)}
  BY <1>1, MapElements, CombineElements
<1>4. \A r \in Elements(a) : r \in Reason
  BY MapTypes DEF Elements
<1>5. Elements(MapCause(a, f)) = {MapReason(r, f) : r \in Elements(a)}
  BY MapElements
<1>6. \A r \in Elements(a) : MapReason(r, f).tag = r.tag /\ (r.tag # "Fail" => MapReason(r, f) = r)
  BY <1>4, MapReasonFunctor
<1>7. \A tag \in {"Fail", "Die", "Interrupt"} : Has(MapCause(a, f), tag) <=> Has(a, tag)
  BY <1>5, <1>6, HasElements
<1>8. Interruptors(MapCause(a, f)) = Interruptors(a)
  BY <1>5, <1>6 DEF Interruptors
<1> QED BY <1>2, <1>3, <1>7, <1>8

-----------------------------------------------------------------------------
(* Exit *)

LEMMA ExitCases ==
  ASSUME NEW e \in Exits
  PROVE  \/ e = Success(e.value) /\ e.tag = "Success" /\ e.value \in Value
         \/ e = Failure(e.cause) /\ e.tag = "Failure" /\ e.cause \in Causes
  BY DEF Exits, Success, Failure

LEMMA ExitTags ==
  /\ \A v : Success(v).tag = "Success" /\ Success(v).value = v
  /\ \A c : Failure(c).tag = "Failure" /\ Failure(c).cause = c
  /\ \A v \in Value : Success(v) \in Exits
  /\ \A c \in Causes : Failure(c) \in Exits
  BY DEF Exits, Success, Failure

THEOREM ExitIsBifunctor ==
  ASSUME NEW e \in Exits, NEW f \in [Value -> Value], NEW g \in [Value -> Value],
         NEW h \in [Value -> Value], NEW k \in [Value -> Value]
  PROVE  /\ MapExit(e, f) \in Exits /\ MapError(e, f) \in Exits
         /\ MapBoth(e, [v \in Value |-> v], [v \in Value |-> v]) = e
         /\ MapBoth(MapBoth(e, f, g), h, k) = MapBoth(e, [v \in Value |-> h[f[v]]], [v \in Value |-> k[g[v]]])
         /\ MapBoth(e, f, g) = MapExit(MapError(e, f), g)
         /\ MapBoth(e, f, g) = MapError(MapExit(e, g), f)
<1>1. CASE e = Success(e.value) /\ e.tag = "Success" /\ e.value \in Value
  BY <1>1, ExitTags DEF MapExit, MapError, MapBoth
<1>2. CASE e = Failure(e.cause) /\ e.tag = "Failure" /\ e.cause \in Causes
  <2>1. MapCause(e.cause, f) \in Causes
    BY <1>2, MapTypes
  <2>2. /\ MapCause(e.cause, [v \in Value |-> v]) = e.cause
        /\ MapCause(MapCause(e.cause, f), h) = MapCause(e.cause, [v \in Value |-> h[f[v]]])
    BY <1>2, MapIsFunctor
  <2> QED BY <1>2, <2>1, <2>2, ExitTags DEF MapExit, MapError, MapBoth
<1> QED BY <1>1, <1>2, ExitCases

LEMMA ReasonsType ==
  ASSUME NEW e \in Exits
  PROVE  Reasons(e) \in Seq(Reason) /\ (Reasons(e) = <<>> <=> e.tag = "Success" \/ e = Failure(<<>>))
  BY ExitCases, ExitTags DEF Reasons, Causes

(* asVoidAll has the reasons of every failure in order.  It fails when one  *)
(* of the exits does, unless the failures have no reason: see the bug in    *)
(* repros/bugs/data-exit-asvoidall-empty-cause.ts                          *)
LEMMA CollectAll ==
  ASSUME NEW exits \in Seq(Exits)
  PROVE  /\ Collected(exits) \in Seq(Reason)
         /\ Elements(Collected(exits)) = UNION {Elements(Reasons(exits[i])) : i \in 1..Len(exits)}
         /\ Collected(exits) = <<>> <=> \A i \in 1..Len(exits) : Reasons(exits[i]) = <<>>
<1> DEFINE P(t) == /\ Collected(t) \in Seq(Reason)
                   /\ Elements(Collected(t)) = UNION {Elements(Reasons(t[i])) : i \in 1..Len(t)}
                   /\ Collected(t) = <<>> <=> \A i \in 1..Len(t) : Reasons(t[i]) = <<>>
<1>1. P(<<>>)
  <2>1. Collected(<<>>) = <<>>
    BY CollectedFold, FoldEmpty, Isa
  <2> QED BY <2>1, ElementsEmpty
<1>2. ASSUME NEW t \in Seq(Exits), NEW x \in Exits, P(t) PROVE P(Append(t, x))
  <2> DEFINE u == Collected(t)
             w == Append(t, x)
  <2>1. Collected(Append(t, x)) = u \o Reasons(x)
    BY CollectedFold, FoldAppend, Isa DEF Collect
  <2>2. u \in Seq(Reason) /\ Reasons(x) \in Seq(Reason)
    BY <1>2, ReasonsType
  <2>3. /\ u \o Reasons(x) \in Seq(Reason)
        /\ Elements(u \o Reasons(x)) = Elements(u) \cup Elements(Reasons(x))
        /\ u \o Reasons(x) = <<>> <=> u = <<>> /\ Reasons(x) = <<>>
    <3>1. u \o Reasons(x) \in Seq(Reason)
      BY <2>2
    <3>2. Elements(u \o Reasons(x)) = Elements(u) \cup Elements(Reasons(x))
      BY <2>2, ElementsConcat
    <3>3. u \o Reasons(x) = <<>> <=> u = <<>> /\ Reasons(x) = <<>>
      BY <2>2, ConcatEqualIffEmpty
    <3> QED BY <3>1, <3>2, <3>3
  <2>4. /\ Len(t) \in Nat /\ Len(w) = Len(t) + 1
        /\ \A i \in 1..Len(t) : w[i] = t[i]
        /\ w[Len(t) + 1] = x
    OBVIOUS
  <2>5. 1..Len(w) = 1..Len(t) \cup {Len(t) + 1}
    BY <2>4
  <2>6. /\ Elements(u) = UNION {Elements(Reasons(t[i])) : i \in 1..Len(t)}
        /\ u = <<>> <=> \A i \in 1..Len(t) : Reasons(t[i]) = <<>>
    BY <1>2
  <2> HIDE DEF u, w
  <2>7. UNION {Elements(Reasons(w[i])) : i \in 1..Len(w)}
          = (UNION {Elements(Reasons(t[i])) : i \in 1..Len(t)}) \cup Elements(Reasons(x))
    <3> DEFINE Part(v, i) == Elements(Reasons(v[i]))
    <3>1. \A i \in 1..Len(t) : Part(w, i) = Part(t, i)
      BY <2>4
    <3>2. Part(w, Len(t) + 1) = Elements(Reasons(x))
      BY <2>4
    <3> HIDE DEF Part
    <3>3. UNION {Part(w, i) : i \in 1..Len(w)} = (UNION {Part(t, i) : i \in 1..Len(t)}) \cup Elements(Reasons(x))
      BY <2>5, <3>1, <3>2
    <3> QED BY <3>3 DEF Part
  <2>8. (\A i \in 1..Len(w) : Reasons(w[i]) = <<>>)
          <=> (\A i \in 1..Len(t) : Reasons(t[i]) = <<>>) /\ Reasons(x) = <<>>
    BY <2>4, <2>5
  <2>9. /\ Collected(w) \in Seq(Reason)
        /\ Elements(Collected(w)) = UNION {Elements(Reasons(w[i])) : i \in 1..Len(w)}
        /\ Collected(w) = <<>> <=> \A i \in 1..Len(w) : Reasons(w[i]) = <<>>
    BY <2>1, <2>3, <2>6, <2>7, <2>8 DEF w
  <2> QED BY <2>9 DEF w
<1> HIDE DEF P
<1>3. \A t \in Seq(Exits) : P(t)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

THEOREM AsVoidAllCollects ==
  ASSUME NEW exits \in Seq(Exits), \A i \in 1..Len(exits) : exits[i] # Failure(<<>>)
  PROVE  /\ AsVoidAll(exits).tag = "Success" <=> \A i \in 1..Len(exits) : exits[i].tag = "Success"
         /\ AsVoidAll(exits).tag = "Failure" =>
              Elements(AsVoidAll(exits).cause) = UNION {Elements(Reasons(exits[i])) : i \in 1..Len(exits)}
<1>1. \A i \in 1..Len(exits) : exits[i] \in Exits
  OBVIOUS
<1>2. \A i \in 1..Len(exits) : Reasons(exits[i]) = <<>> <=> exits[i].tag = "Success"
  BY <1>1, ReasonsType
<1> QED BY <1>2, CollectAll, ExitTags DEF AsVoidAll

-----------------------------------------------------------------------------

LEMMA SmallTypes ==
  /\ SmallCauses \subseteq Causes
  /\ UNION {[1..n -> TinyExits] : n \in 0..2} \subseteq Seq(Exits)
<1>1. \A A, B : A \subseteq B => \A n \in Nat : [1..n -> A] \subseteq Seq(B)
  <2> SUFFICES ASSUME NEW A, NEW B, A \subseteq B, NEW n \in Nat, NEW s \in [1..n -> A] PROVE s \in Seq(B)
    OBVIOUS
  <2>1. s \in [1..n -> B]
    OBVIOUS
  <2> QED BY <2>1
<1>2. TinyExits \subseteq Exits
  <2>1. UNION {[1..n -> Reason] : n \in 0..1} \subseteq Causes
    BY <1>1 DEF Causes
  <2> QED BY <2>1 DEF TinyExits, Exits
<1>3. SmallCauses \subseteq Causes
  BY <1>1 DEF SmallCauses, Causes
<1> QED BY <1>1, <1>2, <1>3

THEOREM Safe == Spec => [](CombineKeeps /\ AsVoidAllFails)
<1> DEFINE Called == call \in CauseCalls \cup ExitCalls /\ answer = Answer(call)
<1>1. ASSUME Called, call.op = "combine" PROVE CombineKeeps
  <2>1. call.self \in Causes /\ call.that \in Causes
    BY <1>1, SmallTypes DEF CauseCalls, ExitCalls
  <2>2. answer = [cause |-> Combine(call.self, call.that)]
    BY <1>1 DEF Answer
  <2> QED BY <2>1, <2>2, CombineElements DEF CombineKeeps
<1>2. ASSUME Called, call.op = "asVoidAll" PROVE AsVoidAllFails
  <2>1. call.exits \in Seq(Exits)
    BY <1>2, SmallTypes DEF CauseCalls, ExitCalls
  <2>2. answer = [exit |-> AsVoidAll(call.exits)]
    BY <1>2 DEF Answer
  <2> QED BY <2>1, <2>2, AsVoidAllCollects DEF AsVoidAllFails
<1>3. call = NoCall \/ Called => CombineKeeps /\ AsVoidAllFails
  BY <1>1, <1>2 DEF NoCall, CombineKeeps, AsVoidAllFails
<1>4. Init => call = NoCall \/ Called
  BY DEF Init
<1>5. (call = NoCall \/ Called) /\ [Next]_<<call, answer>> => (call = NoCall \/ Called)'
  BY DEF Next
<1> QED BY <1>3, <1>4, <1>5, PTL DEF Spec
=============================================================================
