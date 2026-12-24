---------------------------- MODULE ScopeProofs ----------------------------
EXTENDS Scope, TLAPS

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY ParallelType DEF Init, Inv, TypeOK, Stamps, OnlyAfterClose, NeverTwice, ReverseOrder,
    NothingForgotten, Registered, Pending
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE ParallelType DEF Inv, TypeOK, Stamps, OnlyAfterClose, NeverTwice, ReverseOrder,
    NothingForgotten, Registered, Pending
  <2>1. ASSUME NEW f \in Finalizers, Add(f) PROVE Inv'
    BY <2>1 DEF Add
  <2>2. ASSUME NEW f \in Finalizers, AddLate(f) PROVE Inv'
    BY <2>2 DEF AddLate
  <2>3. ASSUME Close PROVE Inv'
    BY <2>3 DEF Close, Starts
  <2>4. ASSUME NEW f \in Finalizers, Finish(f) PROVE Inv'
    <3>1. CASE f \in late \/ Parallel
      BY <2>4, <3>1 DEF Finish
    <3>2. CASE ~(f \in late \/ Parallel)
      BY <2>4, <3>2 DEF Finish, Starts
    <3> QED BY <3>1, <3>2
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](OnlyAfterClose /\ NeverTwice /\ ReverseOrder /\ NothingForgotten)
<1>1. Inv => OnlyAfterClose /\ NeverTwice /\ ReverseOrder /\ NothingForgotten
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL
=============================================================================
