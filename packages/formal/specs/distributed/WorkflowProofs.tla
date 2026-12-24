---------------------------- MODULE WorkflowProofs ----------------------------
EXTENDS Workflow, TLAPS

LEMMA Step == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1> USE Types DEF Inv, TypeOK, Phases, Memoised, Waits, NoLostWakeup, Undone
<1>1. CASE Resume
  BY <1>1 DEF Resume
<1>2. CASE Decide
  BY <1>2 DEF Decide
<1>3. CASE Suspend
  BY <1>3 DEF Suspend
<1>4. CASE Signal
  BY <1>4 DEF Signal
<1>5. CASE Crash
  BY <1>5 DEF Crash
<1>6. CASE Complete
  BY <1>6 DEF Complete
<1>7. CASE Fail
  BY <1>7 DEF Fail
<1>8. CASE Undo
  BY <1>8 DEF Undo
<1>9. CASE EndFailed
  BY <1>9 DEF EndFailed
<1>10. ASSUME NEW i \in 1..Steps, Replay(i) PROVE Inv'
  BY <1>10 DEF Replay, MayRun
<1>11. ASSUME NEW i \in 1..Steps, Execute(i) PROVE Inv'
  BY <1>11 DEF Execute, MayRun
<1>12. CASE UNCHANGED vars
  BY <1>12 DEF vars
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12 DEF Next

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY Types DEF Init, Inv, TypeOK, Phases, Memoised, Waits, NoLostWakeup, Undone
<1> QED BY <1>1, Step, PTL DEF Spec

THEOREM Safety == Spec => [](Memoised /\ Waits /\ NoLostWakeup)
<1>1. Inv => Memoised /\ Waits /\ NoLostWakeup
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL

THEOREM StepsHold == Spec => NoRerun /\ ResultIsFinal
<1>1. Inv /\ [Next]_vars => [\A i \in 1..Steps : i <= recorded => runs'[i] = runs[i]]_vars
  BY Types DEF Inv, TypeOK, Next, vars, Resume, Decide, Suspend, Signal, Crash, Complete, Fail, Undo, EndFailed, Replay, Execute,
      MayRun
<1>2. Inv /\ [Next]_vars => [(phase \in {"completed", "failed"}) => phase' = phase]_vars
  BY DEF Next, vars, Resume, Decide, Suspend, Signal, Crash, Complete, Fail, Undo, EndFailed, Replay, Execute,
      MayRun
<1> QED BY <1>1, <1>2, Inductive, PTL DEF Spec, NoRerun, ResultIsFinal

(* A completed deferred always gets the execution running again. *)
THEOREM Liveness == Spec => Wakes
<1> DEFINE Asleep == phase = "suspended" /\ signal /\ wake
           Going == phase = "suspending" /\ signal /\ wake
           Running == phase = "running"
<1>1. Asleep /\ [Next]_vars => Asleep' \/ Running'
  BY DEF Next, vars, Resume, Decide, Suspend, Signal, Crash, Complete, Fail, Undo, EndFailed, Replay, Execute,
      MayRun
<1>2. Asleep /\ <<Next /\ Resume>>_vars => Running'
  BY DEF Next, vars, Resume, Decide, Suspend, Signal, Crash, Complete, Fail, Undo, EndFailed, Replay, Execute,
      MayRun
<1>3. Asleep => ENABLED <<Resume>>_vars
  BY ExpandENABLED DEF Resume, Suspend, vars
<1>4. Going /\ [Next]_vars => Going' \/ Asleep'
  BY DEF Next, vars, Resume, Decide, Suspend, Signal, Crash, Complete, Fail, Undo, EndFailed, Replay, Execute,
      MayRun
<1>5. Going /\ <<Next /\ Suspend>>_vars => Asleep'
  BY DEF Next, vars, Resume, Decide, Suspend, Signal, Crash, Complete, Fail, Undo, EndFailed, Replay, Execute,
      MayRun
<1>6. Going => ENABLED <<Suspend>>_vars
  BY ExpandENABLED DEF Resume, Suspend, vars
<1>7. Inv /\ phase \in {"suspended", "suspending"} /\ signal => Asleep \/ Going
  BY DEF Inv, NoLostWakeup
<1> HIDE DEF Asleep, Going, Running
<1>8. (Running) => phase = "running"
  BY DEF Running
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, Inductive, PTL DEF Spec, Wakes
===============================================================================
