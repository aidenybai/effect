------------------------- MODULE MutableListProofs --------------------------
(* MutableList.tla for lists and batches of any length. *)
EXTENDS MutableList, FiniteSetTheorems, TLAPS

LEMMA HasLeast ==
  ASSUME NEW S, S \subseteq Int, IsFiniteSet(S), S # {}
  PROVE  \E i \in S : \A j \in S : i <= j
<1> DEFINE P(T) == T \subseteq Int /\ T # {} => \E i \in T : \A j \in T : i <= j
<1>1. P({})
  OBVIOUS
<1>2. ASSUME NEW T, NEW x, IsFiniteSet(T), P(T), x \notin T PROVE P(T \cup {x})
  <2> SUFFICES ASSUME T \cup {x} \subseteq Int PROVE \E i \in T \cup {x} : \A j \in T \cup {x} : i <= j
    OBVIOUS
  <2>1. CASE T = {}
    BY <2>1
  <2>2. CASE T # {}
    <3>1. PICK i \in T : \A j \in T : i <= j
      BY <1>2, <2>2
    <3>2. CASE x <= i
      BY <3>1, <3>2
    <3>3. CASE i <= x
      BY <3>1, <3>3
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1, <2>2
<1>3. P(S)
  <2> HIDE DEF P
  <2> QED BY <1>1, <1>2, FS_Induction, IsaM("blast")
<1> QED BY <1>3

LEMMA Grow ==
  ASSUME NEW S, IsFiniteSet(S), NEW a \in Int, NEW n \in Nat, S \cap a..(a + n - 1) = {}
  PROVE  /\ IsFiniteSet(S \cup a..(a + n - 1))
         /\ Cardinality(S \cup a..(a + n - 1)) = Cardinality(S) + n
<1> DEFINE R == a..(a + n - 1)
<1>1. IsFiniteSet(R) /\ Cardinality(R) = IF a > a + n - 1 THEN 0 ELSE a + n - 1 - a + 1
  BY FS_Interval
<1>2. IsFiniteSet(R) /\ Cardinality(R) = n
  BY <1>1
<1>3. Cardinality({}) = 0 /\ Cardinality(S) \in Nat
  BY FS_EmptySet, FS_CardinalityType
<1> HIDE DEF R
<1>4. IsFiniteSet(S \cup R) /\ Cardinality(S \cup R) = Cardinality(S) + Cardinality(R) - Cardinality(S \cap R)
  BY <1>2, FS_Union
<1> QED BY <1>2, <1>3, <1>4 DEF R

LEMMA Shrink ==
  ASSUME NEW S, IsFiniteSet(S), NEW T \in SUBSET S
  PROVE  /\ IsFiniteSet(T) /\ IsFiniteSet(S \ T)
         /\ Cardinality(T) \in Nat /\ Cardinality(S \ T) \in Nat
         /\ Cardinality(S \ T) = Cardinality(S) - Cardinality(T)
<1>1. IsFiniteSet(T) /\ IsFiniteSet(S \ T)
  <2>1. S \ T \in SUBSET S
    OBVIOUS
  <2> QED BY <2>1, FS_Subset
<1>2. Cardinality(T) \in Nat /\ Cardinality(S \ T) \in Nat /\ Cardinality(S) \in Nat
  BY <1>1, FS_CardinalityType
<1>3. Cardinality(S \ T) = Cardinality(S) - Cardinality(S \cap T)
  BY <1>1, FS_Difference
<1>4. S \cap T = T
  OBVIOUS
<1> QED BY <1>1, <1>2, <1>3, <1>4

THEOREM Inductive == Spec => []Inv
<1> USE DEF Inv, TypeOK, Fresh, LengthIsRight, FirstBucketHasFirst
<1>1. Init => Inv
  <2>1. IsFiniteSet({}) /\ Cardinality({}) = 0
    BY FS_EmptySet
  <2> QED BY <2>1 DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW n \in 1..MaxBatch, Append(n) PROVE Inv'
    <3>1. n \in Nat /\ n >= 1 /\ items \cap top..(top + n - 1) = {}
      BY <2>1, ConstantTypes
    <3>2. IsFiniteSet(items') /\ Cardinality(items') = Cardinality(items) + n
      BY <2>1, <3>1, Grow DEF Append
    <3>3. TypeOK' /\ LengthIsRight'
      BY <2>1, <3>1, <3>2 DEF Append
    <3>4. Fresh'
      BY <2>1, <3>1 DEF Append
    <3>5. FirstBucketHasFirst'
      <4>1. CASE items = {}
        BY <2>1, <3>1, <4>1 DEF Append
      <4>2. CASE items # {}
        <5>1. PICK i \in firsts : \A j \in items : i <= j
          BY <4>2
        <5>2. i < top /\ i \in Int /\ i \in firsts'
          BY <2>1, <5>1 DEF Append
        <5> QED BY <2>1, <3>1, <5>1, <5>2 DEF Append
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>3, <3>4, <3>5
  <2>2. ASSUME NEW n \in 1..MaxBatch, Prepend(n) PROVE Inv'
    <3> DEFINE a == bottom - n + 1
    <3>1. n \in Nat /\ n >= 1 /\ a \in Int /\ a + n - 1 = bottom /\ items \cap a..bottom = {}
      BY <2>2, ConstantTypes
    <3>2. IsFiniteSet(items') /\ Cardinality(items') = Cardinality(items) + n
      <4>1. items' = items \cup a..(a + n - 1) /\ items \cap a..(a + n - 1) = {}
        BY <2>2, <3>1 DEF Prepend
      <4> HIDE DEF a
      <4> QED BY <3>1, <4>1, Grow
    <3>3. TypeOK' /\ LengthIsRight'
      BY <2>2, <3>1, <3>2 DEF Prepend
    <3>4. Fresh'
      BY <2>2, <3>1 DEF Prepend
    <3>5. FirstBucketHasFirst'
      BY <2>2, <3>1 DEF Prepend
    <3> QED BY <3>3, <3>4, <3>5
  <2>3. ASSUME NEW n \in 0..MaxItems, NEW isVoid \in BOOLEAN, TakeN(n, isVoid) PROVE Inv'
    <3>1. PICK S \in SUBSET items :
            /\ items' = items \ S
            /\ firsts' = {i \in items \ S : i \in firsts \/ \A j \in items \ S : i <= j}
            /\ length' = length - Cardinality(S)
            /\ UNCHANGED <<top, bottom>>
      BY <2>3 DEF TakeN
    <3>2. IsFiniteSet(items') /\ Cardinality(items') \in Nat /\ Cardinality(items') = length'
      BY <3>1, Shrink
    <3>3. items' # {} => \E i \in items' : \A j \in items' : i <= j
      BY <3>1, <3>2, HasLeast
    <3> QED BY <3>1, <3>2, <3>3
  <2>4. ASSUME NEW S \in SUBSET items, Keep(S) PROVE Inv'
    <3>1. IsFiniteSet(S) /\ Cardinality(S) \in Nat
      BY Shrink
    <3>2. S # {} => \E i \in S : \A j \in S : i <= j
      BY <3>1, HasLeast
    <3> QED BY <2>4, <3>1, <3>2 DEF Keep
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => TakesInOrder
<1>1. [Next]_vars => [out' # {} => items = items' \cup out' /\ \A i \in out', j \in items' : i < j]_vars
  BY DEF Next, Append, Prepend, TakeN, Keep, vars
<1> QED BY <1>1, PTL DEF Spec, TakesInOrder
=============================================================================
