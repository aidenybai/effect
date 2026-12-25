----------------------------- MODULE LruProofs -----------------------------
EXTENDS Lru, FiniteSetTheorems, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE CapacityType DEF Inv, TypeOK, Bounded, KeepsTheMostRecent, Clock, Distinct, Used
<1>1. Init => Inv
  BY FS_EmptySet DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW k \in Keys, Use(k) PROVE Inv'
    <3>0. Cardinality(present) \in Nat
      BY FS_CardinalityType
    <3>1. CASE k \in present
      BY <2>1, <3>1 DEF Use
    <3>2. CASE k \notin present /\ Cardinality(present) < Capacity
      <4>1. IsFiniteSet(present') /\ Cardinality(present') = Cardinality(present) + 1
        BY <2>1, <3>2, FS_AddElement DEF Use
      <4> QED
        BY <2>1, <3>0, <3>2, <4>1 DEF Use
    <3>3. CASE k \notin present /\ ~(Cardinality(present) < Capacity)
      <4>1. PICK old \in present : IsOldest(old) /\ present' = (present \ {old}) \cup {k}
        BY <2>1, <3>3 DEF Use
      <4>2. IsFiniteSet(present \ {old}) /\ Cardinality(present \ {old}) = Cardinality(present) - 1
        BY FS_RemoveElement
      <4>3. IsFiniteSet(present') /\ Cardinality(present') = Cardinality(present)
        BY <3>0, <3>3, <4>1, <4>2, FS_AddElement
      <4>4. \A j \in Keys \ present', i \in present' : last'[j] < last'[i]
        BY <2>1, <3>3, <4>1 DEF Use, IsOldest
      <4>5. TypeOK' /\ Clock' /\ Distinct' /\ Used'
        BY <2>1, <3>3, <4>1 DEF Use
      <4> QED
        BY <4>3, <4>4, <4>5
    <3> QED
      BY <3>1, <3>2, <3>3
  <2>2. ASSUME NEW k \in Keys, Invalidate(k) PROVE Inv'
    <3>1. IsFiniteSet(present') /\ Cardinality(present') <= Cardinality(present)
      BY <2>2, FS_Subset DEF Invalidate
    <3>2. Cardinality(present) \in Nat /\ Cardinality(present') \in Nat
      BY <3>1, FS_CardinalityType
    <3> QED
      BY <2>2, <3>1, <3>2 DEF Invalidate
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars
  <2> QED
    BY <2>1, <2>2, <2>3 DEF Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](Bounded /\ KeepsTheMostRecent)
<1>1. Inv => Bounded /\ KeepsTheMostRecent
  BY DEF Inv
<1> QED
  BY <1>1, Inductive, PTL
=============================================================================
