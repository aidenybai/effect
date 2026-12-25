-------------------------- MODULE IdleTimerProofs --------------------------
EXTENDS IdleTimer, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE TTLType DEF Inv, TypeOK, NoUseAfterRelease, NoLeak, InTime, Timer
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Get
    BY <2>1 DEF Get
  <2>2. CASE Release
    BY <2>2 DEF Release
  <2>3. CASE Touch
    BY <2>3 DEF Touch
  <2>4. CASE Invalidate
    BY <2>4 DEF Invalidate
  <2>5. CASE Ring
    BY <2>5 DEF Ring
  <2>6. ASSUME NEW d \in 1..TTL, Pass(d) PROVE Inv'
    BY <2>6 DEF Pass
  <2>7. CASE UNCHANGED vars
    BY <2>7 DEF vars
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](NoUseAfterRelease /\ NoLeak /\ InTime)
<1>1. Inv => NoUseAfterRelease /\ NoLeak /\ InTime
  BY DEF Inv
<1> QED
  BY <1>1, Inductive, PTL

THEOREM Punctual == Spec => NotTooEarly
<1>1. Inv /\ [Next]_vars => [live /\ ~live' /\ present => now' = used + TTL \/ now' = now]_vars
  <2> SUFFICES ASSUME Inv, Next PROVE live /\ ~live' /\ present => now' = used + TTL \/ now' = now
    BY DEF vars
  <2> QED
    BY TTLType DEF Inv, TypeOK, NoLeak, InTime, Timer, Next, Get, Release, Touch, Invalidate, Ring, Pass
<1> QED
  BY <1>1, Inductive, PTL DEF Spec, NotTooEarly
=============================================================================
