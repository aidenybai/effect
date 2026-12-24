--------------------------- MODULE SchedulerProofs ---------------------------
EXTENDS Scheduler, TLAPS

USE AreNumbers

THEOREM Inductive == Spec => []Inv
<1> USE DEF Inv, TypeOK, NeverForgotten, Bounds, StampsDiffer, RunsInOrder, Before
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW t \in Tasks, Schedule(t) PROVE Inv'
    <3>1. TypeOK' /\ NeverForgotten' /\ Bounds' /\ StampsDiffer'
      BY <2>1 DEF Schedule
    <3>2. RunsInOrder'
      BY <2>1 DEF Schedule
    <3> QED BY <3>1, <3>2
  <2>2. CASE Run
    <3>1. TypeOK' /\ NeverForgotten'
      BY <2>2 DEF Run
    <3>2. Bounds'
      BY <2>2 DEF Run
    <3>3. StampsDiffer'
      BY <2>2 DEF Run
    <3>4. RunsInOrder'
      <4> SUFFICES ASSUME NEW t \in Tasks, NEW u \in Tasks,
                          place'[t] # 0, place'[u] # 0, Before(t, u)'
                   PROVE place'[t] < place'[u]
        OBVIOUS
      <4>1. CASE place[t] # 0 /\ place[u] # 0
        BY <2>2, <4>1 DEF Run
      <4>2. CASE place[t] # 0 /\ place[u] = 0
        BY <2>2, <4>2 DEF Run
      <4>3. CASE place[t] = 0 /\ place[u] = 0
        BY <2>2, <4>3 DEF Run
      <4>4. CASE place[t] = 0 /\ place[u] # 0
        BY <2>2, <4>4 DEF Run
      <4> QED BY <4>1, <4>2, <4>3, <4>4
    <3> QED BY <3>1, <3>2, <3>3, <3>4
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Once == Spec => RunsOnce
<1>1. [Next]_vars => [\A t \in Tasks : place[t] # 0 => place'[t] = place[t]]_vars
  BY DEF Next, Run, Schedule, vars
<1> QED BY <1>1, PTL DEF Spec, RunsOnce
=============================================================================
