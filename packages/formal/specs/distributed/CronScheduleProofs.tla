-------------------------- MODULE CronScheduleProofs --------------------------
EXTENDS CronSchedule, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE DEF NeverStops, InOrder, NotEarly, TypeOK, Inv
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Next, vars, Tick, Run, Schedule, Reply, Crash
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](NeverStops /\ InOrder /\ NotEarly)
<1>1. Inv => NeverStops /\ InOrder /\ NotEarly
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL
===============================================================================
