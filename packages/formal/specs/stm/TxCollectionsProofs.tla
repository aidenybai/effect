-------------------------- MODULE TxCollectionsProofs --------------------------
EXTENDS TxCollections, SequenceTheorems, TLAPS

THEOREM TakenLength ==
  ASSUME NEW S, NEW s \in Seq(S), NEW n \in Nat
  PROVE  /\ Taken(s, n) \in Seq(S)
         /\ Len(Taken(s, n)) = Min(n, Len(s))
         /\ \A i \in 1..Min(n, Len(s)) : Taken(s, n)[i] = s[i]
BY DEF Taken, Min

THEOREM DroppedLength ==
  ASSUME NEW S, NEW s \in Seq(S), NEW n \in Nat
  PROVE  /\ Dropped(s, n) \in Seq(S)
         /\ Len(Dropped(s, n)) = Len(s) - Min(n, Len(s))
         /\ \A i \in 1..(Len(s) - Min(n, Len(s))) : Dropped(s, n)[i] = s[n + i]
BY DEF Dropped, Min

(* What take keeps and what drop keeps make up the chunk. *)
THEOREM TakenDropped ==
  ASSUME NEW S, NEW s \in Seq(S), NEW n \in Nat
  PROVE  Taken(s, n) \o Dropped(s, n) = s
<1> DEFINE L == Taken(s, n) \o Dropped(s, n)
           k == Min(n, Len(s))
<1>1. k \in 0..Len(s) /\ (k = n \/ k = Len(s))
  BY DEF Min
<1>2. /\ Taken(s, n) \in Seq(S) /\ Len(Taken(s, n)) = k
      /\ \A i \in 1..k : Taken(s, n)[i] = s[i]
  BY TakenLength
<1>3. /\ Dropped(s, n) \in Seq(S) /\ Len(Dropped(s, n)) = Len(s) - k
      /\ \A i \in 1..(Len(s) - k) : Dropped(s, n)[i] = s[n + i]
  BY DroppedLength
<1> HIDE DEF k
<1>4. L \in Seq(S) /\ Len(L) = Len(s)
  BY <1>1, <1>2, <1>3
<1>5. ASSUME NEW i \in 1..Len(s) PROVE L[i] = s[i]
  <2>1. CASE i <= k
    BY <1>1, <1>2, <1>3, <2>1
  <2>2. CASE i > k
    <3>1. k = n /\ i - k \in 1..(Len(s) - k)
      BY <1>1, <2>2
    <3>2. L[i] = Dropped(s, n)[i - k]
      BY <1>1, <1>2, <1>3, <2>2
    <3> QED BY <1>1, <1>3, <3>1, <3>2
  <2> QED BY <1>1, <2>1, <2>2
<1> QED BY <1>4, <1>5, SeqEqual

THEOREM SliceElements ==
  ASSUME NEW S, NEW s \in Seq(S), NEW start \in Nat, NEW end \in Nat, start <= end, end <= Len(s)
  PROVE  /\ Len(Slice(s, start, end)) = end - start
         /\ \A i \in 1..(end - start) : Slice(s, start, end)[i] = s[start + i]
BY DEF Slice, Taken, Dropped, Min

THEOREM Joins ==
  ASSUME NEW S, NEW a \in Seq(S), NEW b \in Seq(S), NEW x \in S
  PROVE  /\ Len(a \o b) = Len(a) + Len(b)
         /\ Taken(a \o b, Len(a)) = a
         /\ Append(a, x) = a \o <<x>>
<1>1. Len(a \o b) = Len(a) + Len(b) /\ a \o b \in Seq(S)
  OBVIOUS
<1>2. Taken(a \o b, Len(a)) = a
  <2>1. Taken(a \o b, Len(a)) \in Seq(S) /\ Len(Taken(a \o b, Len(a))) = Len(a)
    BY <1>1 DEF Taken, Min
  <2>2. \A i \in 1..Len(a) : Taken(a \o b, Len(a))[i] = a[i]
    BY <1>1 DEF Taken, Min
  <2> QED BY <2>1, <2>2, SeqEqual
<1>3. Append(a, x) = a \o <<x>>
  <2>1. Append(a, x) \in Seq(S) /\ a \o <<x>> \in Seq(S) /\ Len(Append(a, x)) = Len(a \o <<x>>)
    OBVIOUS
  <2>2. \A i \in 1..Len(Append(a, x)) : Append(a, x)[i] = (a \o <<x>>)[i]
    OBVIOUS
  <2> QED BY <2>1, <2>2, SeqEqual
<1> QED BY <1>1, <1>2, <1>3

THEOREM Subsets ==
  ASSUME NEW a, NEW b
  PROVE  /\ a \subseteq b <=> a \cup b = b
         /\ a \subseteq b <=> a \cap b = a
         /\ a \subseteq b <=> Difference(a, b) = {}
BY DEF Difference

THEOREM Splits ==
  ASSUME NEW a, NEW b
  PROVE  /\ (a \cap b) \cup Difference(a, b) = a
         /\ (a \cap b) \cap Difference(a, b) = {}
         /\ Difference(a, b) \cap b = {}
         /\ Difference(a, b) \cup b = a \cup b
BY DEF Difference

THEOREM AddRemove ==
  ASSUME NEW a, NEW x
  PROVE  /\ x \in a \cup {x}
         /\ x \notin a \ {x}
         /\ x \notin a => (a \cup {x}) \ {x} = a
         /\ x \in a => (a \ {x}) \cup {x} = a
OBVIOUS
=============================================================================
