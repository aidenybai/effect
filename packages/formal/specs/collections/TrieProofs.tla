----------------------------- MODULE TrieProofs -----------------------------
EXTENDS Trie, LexicographicProofs

LEMMA WordTypes == Words \subseteq Seq(Int) /\ \A w \in Words : Len(w) \in Nat
BY Types

THEOREM Inductive == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK, Tries
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  BY DEF TypeOK, Tries, Next, Insert, Remove, Publish, vars
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Isolation == Spec => [][trie' # trie => OneWord /\ published' = published]_vars
<1>1. TypeOK /\ [Next]_vars => [trie' # trie => OneWord /\ published' = published]_vars
  BY DEF TypeOK, Tries, Next, Insert, Remove, Publish, vars, OneWord
<1> QED BY <1>1, Inductive, PTL DEF Spec

(* longestPrefixOf has an answer exactly when a prefix is held, and only one. *)
THEOREM LongestPrefixExists ==
  ASSUME NEW t \in Tries, NEW word \in Seq(Int), \E p \in Held(t) : IsPrefix(p, word)
  PROVE  \E p \in Held(t) : IsLongestPrefix(t, p, word)
<1>1. Held(t) \in SUBSET Seq(Int)
  BY WordTypes DEF Held
<1> QED BY <1>1, LongestPrefix DEF IsLongestPrefix, AllWords

THEOREM LongestPrefixUnique ==
  ASSUME NEW t \in Tries, NEW word \in Seq(Int), NEW p, NEW q,
         IsLongestPrefix(t, p, word), IsLongestPrefix(t, q, word)
  PROVE  p = q
<1>1. Len(p) \in Nat /\ Len(q) \in Nat
  BY WordTypes DEF IsLongestPrefix, Held
<1> QED BY <1>1 DEF IsLongestPrefix

(* Inserting a word changes the longest prefix of the words that it starts, and of no other. *)
THEOREM InsertLocal ==
  ASSUME NEW t \in Tries, NEW w \in Words, NEW v \in Values, NEW word \in Seq(Int), NEW p,
         ~IsPrefix(w, word)
  PROVE  IsLongestPrefix(t, p, word) <=> IsLongestPrefix([t EXCEPT ![w] = v], p, word)
BY Types DEF IsLongestPrefix, Held, Tries

(* The order of the words settles what the iterators yield. *)
THEOREM ListingUnique ==
  ASSUME NEW t \in Tries, NEW a \in Seq(Words), NEW b \in Seq(Words), IsListing(t, a), IsListing(t, b)
  PROVE  a = b
<1> DEFINE Same(i) == i \in 1..Len(a) \/ i \in 1..Len(b) => i \in 1..Len(a) /\ i \in 1..Len(b) /\ a[i] = b[i]
<1>1. Len(a) \in Nat /\ Len(b) \in Nat
  OBVIOUS
<1>2. \A i \in 1..Len(a) : a[i] \in AllWords /\ \E j \in 1..Len(b) : a[i] = b[j]
  BY WordTypes DEF IsListing, AllWords
<1>3. \A i \in 1..Len(b) : b[i] \in AllWords /\ \E j \in 1..Len(a) : b[i] = a[j]
  BY WordTypes DEF IsListing, AllWords
<1>4. (\A i, j \in 1..Len(a) : i < j => Less(a[i], a[j])) /\ (\A i, j \in 1..Len(b) : i < j => Less(b[i], b[j]))
  BY DEF IsListing
<1>5. ASSUME NEW n \in Nat, \A m \in 0..(n - 1) : Same(m) PROVE Same(n)
  <2>1. ASSUME n \in 1..Len(a) PROVE \E j \in 1..Len(b) : a[n] = b[j] /\ n <= j
    <3>1. PICK j \in 1..Len(b) : a[n] = b[j]
      BY <1>2, <2>1
    <3>2. ASSUME j < n PROVE FALSE
      <4>1. a[j] = b[j] /\ j \in 1..Len(a)
        BY <1>5, <3>2
      <4>2. Less(a[j], a[n])
        BY <1>4, <2>1, <3>2, <4>1
      <4> QED BY <1>2, <2>1, <3>1, <4>1, <4>2, Irreflexive
    <3> QED BY <1>1, <3>1, <3>2
  <2>2. ASSUME n \in 1..Len(b) PROVE \E j \in 1..Len(a) : b[n] = a[j] /\ n <= j
    <3>1. PICK j \in 1..Len(a) : b[n] = a[j]
      BY <1>3, <2>2
    <3>2. ASSUME j < n PROVE FALSE
      <4>1. a[j] = b[j] /\ j \in 1..Len(b)
        BY <1>5, <3>2
      <4>2. Less(b[j], b[n])
        BY <1>4, <2>2, <3>2, <4>1
      <4> QED BY <1>3, <2>2, <3>1, <4>1, <4>2, Irreflexive
    <3> QED BY <1>1, <3>1, <3>2
  <2>3. ASSUME n \in 1..Len(a) \/ n \in 1..Len(b) PROVE n \in 1..Len(a) /\ n \in 1..Len(b)
    BY <1>1, <2>1, <2>2, <2>3
  <2>4. ASSUME n \in 1..Len(a), n \in 1..Len(b) PROVE a[n] = b[n]
    <3>1. PICK j \in 1..Len(b) : a[n] = b[j] /\ n <= j
      BY <2>1, <2>4
    <3>2. PICK k \in 1..Len(a) : b[n] = a[k] /\ n <= k
      BY <2>2, <2>4
    <3>3. CASE n = j \/ n = k
      BY <3>1, <3>2, <3>3
    <3>4. CASE n < j /\ n < k
      <4>1. Less(b[n], a[n]) /\ Less(a[n], b[n])
        BY <1>4, <2>4, <3>1, <3>2, <3>4
      <4> QED BY <1>2, <1>3, <2>4, <4>1, Asymmetric
    <3> QED BY <1>1, <3>1, <3>2, <3>3, <3>4
  <2> QED BY <2>3, <2>4
<1>6. \A n \in Nat : Same(n)
  <2> HIDE DEF Same
  <2> QED BY <1>5, GeneralNatInduction, Isa
<1>7. Len(a) = Len(b)
  <2>1. ASSUME Len(a) < Len(b) PROVE FALSE
    BY <1>1, <1>6, <2>1
  <2>2. ASSUME Len(b) < Len(a) PROVE FALSE
    BY <1>1, <1>6, <2>2
  <2> QED BY <1>1, <2>1, <2>2
<1>8. \A i \in 1..Len(a) : a[i] = b[i]
  BY <1>1, <1>6
<1> QED BY <1>7, <1>8, SeqEqual
=============================================================================
