--------------------------- MODULE TxSemaphoreProofs ---------------------------
EXTENDS TxSemaphore, FiniteSetTheorems, TLAPS

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY CapacityNat, FS_EmptySet DEF Init, Inv, TypeOK, CountsHolders
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE CapacityNat DEF Inv, TypeOK, CountsHolders
  <2>0. Cardinality(holders) \in Nat
    BY FS_CardinalityType
  <2>1. ASSUME NEW f \in Fibers, Acquire(f) PROVE Inv'
    BY <2>0, <2>1, FS_AddElement DEF Acquire
  <2>2. ASSUME NEW f \in Fibers, Release(f) PROVE Inv'
    <3>1. Cardinality(holders \ {f}) = Cardinality(holders) - 1 /\ IsFiniteSet(holders \ {f})
      BY <2>2, FS_RemoveElement DEF Release
    <3>2. Cardinality(holders \ {f}) \in Nat
      BY <3>1, FS_CardinalityType
    <3> QED BY <2>0, <2>2, <3>1, <3>2 DEF Release
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](NeverOverdrawn /\ ReturnsAll)
<1>1. Inv => NeverOverdrawn /\ ReturnsAll
  BY CapacityNat, FS_EmptySet, FS_CardinalityType
  DEF Inv, TypeOK, CountsHolders, NeverOverdrawn, ReturnsAll
<1> QED BY <1>1, Inductive, PTL
=============================================================================
