------------------------ MODULE FiberCollectionProofs ------------------------
EXTENDS FiberCollection, TLAPS

USE NobodyNotFiber
USE DEF Inv, TypeOK, ClosedIsEmpty, RunningIsHeld, OnePerKey, HeldIsLive, FailureFailed, Live

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW f \in Fibers, Run(f) PROVE Inv'
    BY <2>1 DEF Run
  <2>2. ASSUME NEW f \in Fibers, End(f) PROVE Inv'
    BY <2>2 DEF End
  <2>3. ASSUME NEW keys \in SUBSET Keys, Remove(keys) PROVE Inv'
    BY <2>3 DEF Remove
  <2>4. CASE Close
    BY <2>4 DEF Close
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM First == Spec => FirstFailureWins
<1>1. [Next]_vars => [failure # Nobody => failure' = failure]_vars
  BY DEF Next, Run, End, Remove, Close, vars
<1> QED BY <1>1, PTL DEF Spec, FirstFailureWins

THEOREM NoStart == Spec => NothingStartsAfterClose
<1>1. Inv /\ [Next]_vars => [status # "open" => \A f \in Fibers : fiber'[f] = "new" <=> fiber[f] = "new"]_vars
  BY DEF Next, Run, End, Remove, Close, vars
<1> QED BY <1>1, Inductive, PTL DEF Spec, NothingStartsAfterClose
=============================================================================
