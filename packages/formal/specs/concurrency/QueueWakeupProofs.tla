-------------------------- MODULE QueueWakeupProofs --------------------------
EXTENDS QueueWakeup, TLAPS

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY ConstantTypes DEF Init, Inv, TypeOK, NoLostWakeup, NoIdleSlot
<1>2. Inv /\ [Next]_vars => Inv'
  BY ConstantTypes
  DEF Inv, TypeOK, NoLostWakeup, NoIdleSlot, Next, vars, Offer, Take, Wait, WakeUp, InterruptConsumer,
      InterruptProducer, Leave, Total, Min
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](NoLostWakeup /\ NoIdleSlot)
<1>1. Inv => NoLostWakeup /\ NoIdleSlot
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL

THEOREM Liveness == FairSpec => NobodyStarves
<1>1. Inv /\ Starving /\ <<WakeUp>>_vars => (~Starving)'
  BY ConstantTypes DEF Inv, TypeOK, Starving, WakeUp, Leave, Total, Min
<1>2. Inv /\ Starving => ENABLED <<WakeUp>>_vars
  <2> SUFFICES ASSUME Inv, Starving PROVE ENABLED <<WakeUp>>_vars
    OBVIOUS
  <2>1. scheduled
    BY DEF Inv, NoLostWakeup, Starving
  <2> QED BY <2>1, ExpandENABLED DEF WakeUp, Leave, vars
<1> QED BY <1>1, <1>2, Inductive, PTL DEF FairSpec, NobodyStarves
=============================================================================
