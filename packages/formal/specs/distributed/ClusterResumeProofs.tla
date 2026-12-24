------------------------- MODULE ClusterResumeProofs -------------------------
EXTENDS ClusterResume, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE Types DEF Replied, ExpectsSuspended, NoLostWake, SuspendsForAReason
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK
  <2>1. CASE Start
    BY <2>1 DEF Start
  <2>2. CASE Decide
    BY <2>2 DEF Decide
  <2>3. CASE Suspend
    BY <2>3 DEF Suspend, Reply
  <2>4. CASE Complete
    BY <2>4 DEF Complete, Reply
  <2>5. ASSUME NEW w \in Wakes, Arrive(w) PROVE Inv'
    BY <2>5 DEF Arrive
  <2>6. ASSUME NEW w \in Wakes, Read(w) PROVE Inv'
    BY <2>6 DEF Read
  <2>7. ASSUME NEW w \in Wakes, Reset(w) PROVE Inv'
    BY <2>7 DEF Reset
  <2>8. CASE Crash
    BY <2>8 DEF Crash
  <2>9. CASE UNCHANGED vars
    BY <2>9 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => []NoLostWake
<1>1. Inv => NoLostWake
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL

THEOREM Final == Spec => ResultIsFinal
<1>1. Inv /\ [Next]_vars => [run = "complete" => run' = "complete" /\ reply' = reply]_vars
  BY DEF Inv, TypeOK, Replied, ExpectsSuspended, Next, vars, Start, Decide, Suspend, Complete, Reply, Arrive, Read,
    Reset, Crash
<1> QED BY <1>1, Inductive, PTL DEF Spec, ResultIsFinal
===============================================================================
