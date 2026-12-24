------------------------------- MODULE Workflow -------------------------------
(***************************************************************************)
(* One execution of a workflow of effect/workflow. Its handler runs        *)
(* Steps activities in order and waits for a deferred before the activity  *)
(* Wait. A replay starts at the first activity and takes the recorded      *)
(* results. The execution suspends in two steps, first deciding and then   *)
(* storing it, and the deferred may complete in between. A failure undoes  *)
(* the completed activities in reverse order.                              *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Steps, Wait

ASSUME Types == Steps \in Nat /\ Wait \in 1..Steps

VARIABLES phase, position, recorded, runs, signal, wake, undone

vars == <<phase, position, recorded, runs, signal, wake, undone>>

(* recorded is the number of activities with a stored result. *)
Init ==
  /\ phase = "suspended"
  /\ position = 0
  /\ recorded = 0
  /\ runs = [i \in 1..Steps |-> 0]
  /\ signal = FALSE
  /\ wake = TRUE
  /\ undone = Steps + 1

(*
 Only one caller starts the execution. The in-memory engine lets a second one die while the first is still setting up:
 repros/bugs/distributed-workflow-memory-concurrent-execute.ts
*)
Resume ==
  /\ phase = "suspended" /\ wake
  /\ phase' = "running"
  /\ position' = 0
  /\ wake' = FALSE
  /\ UNCHANGED <<recorded, runs, signal, undone>>

MayRun(i) == phase = "running" /\ position = i - 1 /\ i \in 1..Steps /\ (i = Wait => signal)

Replay(i) ==
  /\ MayRun(i) /\ i <= recorded
  /\ position' = i
  /\ UNCHANGED <<phase, recorded, runs, signal, wake, undone>>

(* The effect of an activity happens before its result is stored, so a crash can repeat it. *)
Execute(i) ==
  /\ MayRun(i) /\ i > recorded
  /\ runs' = [runs EXCEPT ![i] = @ + 1]
  /\ \/ recorded' = i /\ position' = i /\ UNCHANGED <<phase, wake>>
     \/ phase' = "suspended" /\ wake' = TRUE /\ UNCHANGED <<recorded, position>>
  /\ UNCHANGED <<signal, undone>>

Decide ==
  /\ phase = "running" /\ position = Wait - 1 /\ ~signal
  /\ phase' = "suspending"
  /\ UNCHANGED <<position, recorded, runs, signal, wake, undone>>

Suspend ==
  /\ phase = "suspending"
  /\ phase' = "suspended"
  /\ UNCHANGED <<position, recorded, runs, signal, wake, undone>>

(* Completing the deferred asks for a resume, whatever the execution does. *)
Signal ==
  /\ ~signal
  /\ signal' = TRUE
  /\ wake' = TRUE
  /\ UNCHANGED <<phase, position, recorded, runs, undone>>

Crash ==
  /\ phase \in {"running", "suspending"}
  /\ phase' = "suspended"
  /\ wake' = TRUE
  /\ UNCHANGED <<position, recorded, runs, signal, undone>>

Complete ==
  /\ phase = "running" /\ position = Steps
  /\ phase' = "completed"
  /\ UNCHANGED <<position, recorded, runs, signal, wake, undone>>

Fail ==
  /\ phase = "running"
  /\ phase' = "undoing"
  /\ undone' = position + 1
  /\ UNCHANGED <<position, recorded, runs, signal, wake>>

Undo ==
  /\ phase = "undoing" /\ undone > 1
  /\ undone' = undone - 1
  /\ UNCHANGED <<phase, position, recorded, runs, signal, wake>>

EndFailed ==
  /\ phase = "undoing" /\ undone = 1
  /\ phase' = "failed"
  /\ UNCHANGED <<position, recorded, runs, signal, wake, undone>>

Next ==
  \/ Resume \/ Decide \/ Suspend \/ Signal \/ Crash \/ Complete \/ Fail \/ Undo \/ EndFailed
  \/ \E i \in 1..Steps : Replay(i) \/ Execute(i)

Spec == Init /\ [][Next]_vars /\ WF_vars(Resume) /\ WF_vars(Suspend)

Phases == {"suspended", "running", "suspending", "completed", "undoing", "failed"}

TypeOK ==
  /\ phase \in Phases
  /\ position \in 0..Steps
  /\ recorded \in 0..Steps
  /\ runs \in [1..Steps -> Nat]
  /\ signal \in BOOLEAN
  /\ wake \in BOOLEAN
  /\ undone \in 1..(Steps + 1)

(* The handler never gets past an activity that has no stored result. *)
Memoised == position <= recorded /\ \A i \in 1..Steps : i <= recorded => runs[i] >= 1

(* The deferred holds back the activities behind it. *)
Waits == recorded >= Wait => signal

(* A suspended execution whose deferred completed is going to resume. *)
NoLostWakeup == phase \in {"suspended", "suspending"} /\ signal => wake

(* While a result is recorded nothing undoes it, and a failure undoes all that completed. *)
Undone ==
  /\ phase \in {"suspended", "running", "suspending", "completed"} => undone = Steps + 1
  /\ phase = "undoing" => undone <= position + 1
  /\ phase = "failed" => undone = 1
  /\ phase = "completed" => recorded = Steps

Inv == TypeOK /\ Memoised /\ Waits /\ NoLostWakeup /\ Undone

(* An activity with a stored result is not executed again. *)
NoRerun == [][\A i \in 1..Steps : i <= recorded => runs'[i] = runs[i]]_vars

ResultIsFinal == [][(phase \in {"completed", "failed"}) => phase' = phase]_vars

Wakes == (phase \in {"suspended", "suspending"} /\ signal) ~> (phase = "running")

Short == \A i \in 1..Steps : runs[i] <= 2
===============================================================================
