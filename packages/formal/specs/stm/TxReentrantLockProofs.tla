------------------------- MODULE TxReentrantLockProofs -------------------------
EXTENDS TxReentrantLock, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE FreeIsNoFiber, DepthNat DEF Inv, TypeOK, Exclusion, CountsWrites
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW f \in Fibers, AcquireRead(f) PROVE Inv'
    BY <2>1 DEF AcquireRead
  <2>2. ASSUME NEW f \in Fibers, ReleaseRead(f) PROVE Inv'
    BY <2>2 DEF ReleaseRead
  <2>3. ASSUME NEW f \in Fibers, AcquireWrite(f) PROVE Inv'
    BY <2>3 DEF AcquireWrite
  <2>4. ASSUME NEW f \in Fibers, ReleaseWrite(f) PROVE Inv'
    BY <2>4 DEF ReleaseWrite
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => []Exclusion
<1>1. Inv => Exclusion
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL

THEOREM Handover == Spec => HandsOver
<1>1. [Next]_vars => [writer # Free => writer' \in {writer, Free}]_vars
  BY FreeIsNoFiber DEF Next, vars, AcquireRead, ReleaseRead, AcquireWrite, ReleaseWrite
<1> QED BY <1>1, PTL DEF Spec, HandsOver
=============================================================================
