--------------------------- MODULE SemaphoreProofs ---------------------------
EXTENDS Semaphore, FiniteSetTheorems, TLAPS

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY PermitsNat, FS_EmptySet DEF Init, Inv, TypeOK, CountsHolders
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE PermitsNat DEF Inv, TypeOK, CountsHolders
  <2>1. ASSUME NEW f \in Fibers, Take(f) PROVE Inv'
    BY <2>1, FS_AddElement DEF Take
  <2>2. ASSUME NEW f \in Fibers, Release(f) PROVE Inv'
    <3>1. Cardinality(held \ {f}) = Cardinality(held) - 1 /\ IsFiniteSet(held \ {f})
      BY <2>2, FS_RemoveElement DEF Release
    <3>2. Cardinality(held \ {f}) \in Nat
      BY <3>1, FS_CardinalityType
    <3> QED BY <2>2, <3>1, <3>2 DEF Release
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => []NeverOverdrawn
<1>1. Inv => NeverOverdrawn
  BY PermitsNat DEF Inv, TypeOK, CountsHolders, NeverOverdrawn
<1> QED BY <1>1, Inductive, PTL
=============================================================================
