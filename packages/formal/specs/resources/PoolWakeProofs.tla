-------------------------- MODULE PoolWakeProofs --------------------------
EXTENDS PoolWake, FiniteSetTheorems, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE CapacityType DEF Inv, TypeOK, EveryFreeSlotHasAWake, EverySlotIsCounted, Disjoint, Known
<1>1. Init => Inv
  BY FS_EmptySet DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW u \in Users, Borrow(u) PROVE Inv'
    <3>1. CASE free > 0 /\ asleep = {}
      <4>1. IsFiniteSet(using') /\ Cardinality(using') = Cardinality(using) + 1
        BY <2>1, <3>1, FS_AddElement DEF Borrow
      <4> QED
        BY <2>1, <3>1, <4>1, FS_CardinalityType DEF Borrow
    <3>2. CASE ~(free > 0 /\ asleep = {})
      BY <2>1, <3>2 DEF Borrow
    <3> QED
      BY <3>1, <3>2
  <2>2. ASSUME NEW u \in Users, Return(u) PROVE Inv'
    <3>1. IsFiniteSet(using') /\ Cardinality(using') = Cardinality(using) - 1
      BY <2>2, FS_RemoveElement DEF Return
    <3> QED
      BY <2>2, <3>1, FS_CardinalityType DEF Return
  <2>3. ASSUME NEW u \in Users, Leave(u) PROVE Inv'
    BY <2>3 DEF Leave
  <2>4. CASE Wake
    <3>1. CASE free > 0 /\ asleep # {}
      <4>1. PICK u \in asleep : using' = using \cup {u} /\ asleep' = asleep \ {u} /\ free' = free - 1
        BY <2>4, <3>1 DEF Wake
      <4>2. IsFiniteSet(using') /\ Cardinality(using') = Cardinality(using) + 1
        BY <4>1, FS_AddElement
      <4> QED
        BY <2>4, <3>1, <4>1, <4>2, FS_CardinalityType DEF Wake
    <3>2. CASE ~(free > 0 /\ asleep # {})
      BY <2>4, <3>2 DEF Wake
    <3> QED
      BY <3>1, <3>2
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => []NobodyIsStranded
<1>1. Inv => NobodyIsStranded
  BY CapacityType, FS_EmptySet DEF Inv, TypeOK, EveryFreeSlotHasAWake, EverySlotIsCounted, NobodyIsStranded
<1> QED
  BY <1>1, Inductive, PTL
=============================================================================
