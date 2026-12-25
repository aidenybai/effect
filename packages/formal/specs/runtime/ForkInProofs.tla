---------------------------- MODULE ForkInProofs -----------------------------
EXTENDS ForkIn, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE OutsideNotFiber DEF Inv, TypeOK, NoEscape, Quiet
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW f \in Fibers, Fork(f) PROVE Inv'
    BY <2>1 DEF Fork
  <2>2. ASSUME NEW finished \in SUBSET Fibers, NEW interrupted \in SUBSET Fibers,
               Advance(finished, interrupted)
        PROVE Inv'
    BY <2>2 DEF Advance, Run
  <2>3. ASSUME NEW finished \in SUBSET Fibers, NEW interrupted \in SUBSET Fibers,
               NEW who \in Fibers \cup {Outside}, Close(who, finished, interrupted)
        PROVE Inv'
    BY <2>3 DEF Close, Run
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Once == Spec => StaysClosed
<1>1. [Next]_vars => [scope = "closed" => scope' = "closed"]_vars
  BY DEF Next, Fork, Advance, Close, vars
<1> QED BY <1>1, PTL DEF Spec, StaysClosed
=============================================================================
