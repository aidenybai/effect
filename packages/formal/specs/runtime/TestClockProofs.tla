--------------------------- MODULE TestClockProofs ---------------------------
EXTENDS TestClock, TLAPS

USE DurationsArePositive
USE DEF Idle, Inv, TypeOK, NeverEarly, NeverLate, BeforeTarget, Asleep

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW s \in Sleepers, Interrupt(s) PROVE Inv'
    BY <2>1 DEF Interrupt
  <2>2. ASSUME NEW s \in Sleepers, Wake(s) PROVE Inv'
    BY <2>2 DEF Wake, Awaken
  <2>3. ASSUME NEW s \in Sleepers, NEW duration \in Durations, Sleep(s, duration) PROVE Inv'
    BY <2>3 DEF Sleep
  <2>4. ASSUME NEW duration \in Durations, Adjust(duration) PROVE Inv'
    BY <2>4 DEF Adjust
  <2>5. CASE Advance
    BY <2>5 DEF Advance, Awaken
  <2>6. CASE Return
    BY <2>6 DEF Return
  <2>7. CASE UNCHANGED vars
    BY <2>7 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Order == Spec => InOrder
<1>1. Inv /\ [Next]_vars =>
        [\A s, u \in Sleepers : Asleep(s) /\ state'[s] = "awake" /\ Asleep(u) => at[s] <= at[u]]_vars
  BY DEF Next, Interrupt, Wake, Awaken, Sleep, Adjust, Advance, Return, vars
<1> QED BY <1>1, Inductive, PTL DEF Spec, InOrder

THEOREM Grows == Spec => TimeGrows
<1>1. Inv /\ [Next]_vars => [now' >= now]_vars
  BY DEF Next, Interrupt, Wake, Awaken, Sleep, Adjust, Advance, Return, vars
<1> QED BY <1>1, Inductive, PTL DEF Spec, TimeGrows
=============================================================================
