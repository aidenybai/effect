--------------------------- MODULE ForkTreeProofs ----------------------------
EXTENDS ForkTree, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE NoFiberNotFiber DEF Inv, TypeOK, NoLeaks, ChildrenAsked, Children, Live, States
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW owner \in Fibers \cup {NoFiber}, NEW child \in Fibers, Fork(owner, child) PROVE Inv'
    BY <2>1 DEF Fork
  <2>2. ASSUME NEW finished \in SUBSET Fibers, NEW over \in SUBSET Fibers,
               NEW interrupted \in SUBSET Fibers, Advance(finished, over, interrupted)
        PROVE Inv'
    <3>1. TypeOK'
      BY <2>2 DEF Advance
    <3>2. NoLeaks'
      BY <2>2 DEF Advance
    <3>3. ChildrenAsked'
      BY <2>2 DEF Advance
    <3> QED BY <3>1, <3>2, <3>3
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Once == Spec => EndsOnce
<1>1. Inv /\ [Next]_vars => [\A f \in Fibers : state[f] = "done" => state'[f] = "done"]_vars
  BY DEF Inv, TypeOK, Next, Fork, Advance, Live, vars
<1> QED BY <1>1, Inductive, PTL DEF Spec, EndsOnce
=============================================================================
