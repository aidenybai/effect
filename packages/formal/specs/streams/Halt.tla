---------------------------------- MODULE Halt --------------------------------
(***************************************************************************)
(* Stream.haltWhen: the stream ends when the signal has come, but the pull *)
(* that is under way still shows its element.                              *)
(***************************************************************************)
EXTENDS Integers

CONSTANT Length

ASSUME LengthType == Length \in Nat

VARIABLES
  phase,
  signal,
  shown,      (* how many elements the consumer has seen                   *)
  late,       (* how many of them it saw behind the signal                 *)
  isClosed

vars == <<phase, signal, shown, late, isClosed>>

Init ==
  /\ phase = "idle"
  /\ signal = "none"
  /\ shown = 0
  /\ late = 0
  /\ isClosed = FALSE

Start ==
  /\ phase = "idle"
  /\ phase' = "running"
  /\ UNCHANGED <<signal, shown, late, isClosed>>

(* The signal succeeds or fails.                                           *)
Signal ==
  /\ phase = "running"
  /\ signal = "none"
  /\ signal' \in {"succeeded", "failed"}
  /\ UNCHANGED <<phase, shown, late, isClosed>>

Show(isLate) ==
  /\ phase = "running"
  /\ shown < Length
  /\ late = 0
  /\ isLate = (signal # "none")
  /\ shown' = shown + 1
  /\ late' = IF isLate THEN 1 ELSE 0
  /\ UNCHANGED signal

(* The stream ends as the signal did, or because it has no more elements.  *)
End ==
  /\ phase' \in {"succeeded", "failed"}
  /\ isClosed' = TRUE
  /\ phase' = signal \/ (shown' = Length /\ phase' = "succeeded")

(* A task can show the last element and end the stream.                    *)
Advance ==
  \/ (\E isLate \in BOOLEAN : Show(isLate)) /\ (UNCHANGED <<phase, isClosed>> \/ End)
  \/ phase = "running" /\ UNCHANGED <<signal, shown, late>> /\ End

Interrupt ==
  /\ phase = "running"
  /\ phase' = "interrupted"
  /\ isClosed' = TRUE
  /\ UNCHANGED <<signal, shown, late>>

Next == Start \/ Signal \/ Advance \/ Interrupt

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ phase \in {"idle", "running", "succeeded", "failed", "interrupted"}
  /\ signal \in {"none", "succeeded", "failed"}
  /\ shown \in 0..Length
  /\ late \in 0..1
  /\ isClosed \in BOOLEAN

(* At most the pull that was under way shows an element behind the signal. *)
Prompt == late <= 1 /\ (signal = "none" => late = 0)

(* Without a signal nothing is lost, and only the signal can fail.         *)
Complete ==
  /\ phase = "succeeded" /\ signal = "none" => shown = Length
  /\ phase = "failed" => signal = "failed"
  /\ phase = "succeeded" /\ signal = "failed" => shown = Length

Closes == phase \in {"succeeded", "failed", "interrupted"} <=> isClosed
===============================================================================
