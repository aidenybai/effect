---------------------------------- MODULE Plan --------------------------------
(***************************************************************************)
(* The attempts of Effect.withExecutionPlan and Stream.withExecutionPlan.  *)
(* The first step allows First attempts, and every other one Others.  Only *)
(* the first step has a `while`, which a fatal error doesn't satisfy.      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Steps, First, Others

ASSUME Constants ==
  Steps \in Nat \ {0} /\ First \in Nat \ {0} /\ Others \in Nat \ {0}

VARIABLES
  kind,       (* "strict" is a stream with preventFallbackOnPartialStream  *)
  phase,
  step,       (* the step of the attempt that is active or was the last    *)
  try,        (* the number of that attempt within its step                *)
  got,        (* whether an attempt of this step emitted an element        *)
  out,        (* for each element emitted, the attempt that it came from   *)
  log         (* the step, number and outcome of every attempt that ended  *)

vars == <<kind, phase, step, try, got, out, log>>

Init ==
  /\ kind = "none"
  /\ phase = "idle"
  /\ step = 0
  /\ try = 0
  /\ got = FALSE
  /\ out = <<>>
  /\ log = <<>>

Limit(s) == IF s = 1 THEN First ELSE Others

Start(k) ==
  /\ phase = "idle"
  /\ kind' = k
  /\ phase' = "running"
  /\ step' = 1
  /\ try' = 1
  /\ UNCHANGED <<got, out, log>>

(* A failed attempt is repeated by its step, then left to the next step.   *)
Fail(outcome) ==
  /\ phase = "running"
  /\ outcome = "fatal" => step = 1
  /\ log' = Append(log, <<step, try, outcome>>)
  /\ UNCHANGED <<kind, out>>
  /\ IF outcome = "failed" /\ try < Limit(step)
     THEN try' = try + 1 /\ UNCHANGED <<phase, step, got>>
     ELSE IF step = Steps \/ (kind = "strict" /\ got)
          THEN phase' = "failed" /\ UNCHANGED <<step, try, got>>
          ELSE step' = step + 1 /\ try' = 1 /\ got' = FALSE /\ UNCHANGED phase

Stop(outcome) ==
  /\ phase = "running"
  /\ phase' = outcome
  /\ log' = Append(log, <<step, try, outcome>>)
  /\ UNCHANGED <<kind, step, try, got, out>>

Emit ==
  /\ phase = "running"
  /\ kind \in {"stream", "strict"}
  /\ out' = Append(out, Len(log) + 1)
  /\ got' = TRUE
  /\ UNCHANGED <<kind, phase, step, try, log>>

Next ==
  \/ \E k \in {"effect", "stream", "strict"} : Start(k)
  \/ \E outcome \in {"failed", "fatal"} : Fail(outcome)
  \/ \E outcome \in {"succeeded", "died", "interrupted"} : Stop(outcome)
  \/ Emit

Spec == Init /\ [][Next]_vars

Outcomes == {"failed", "fatal", "succeeded", "died", "interrupted"}

TypeOK ==
  /\ kind \in {"none", "effect", "stream", "strict"}
  /\ phase \in {"idle", "running", "failed", "succeeded", "died", "interrupted"}
  /\ step \in 0..Steps
  /\ try \in Nat
  /\ got \in BOOLEAN
  /\ out \in Seq(Nat)
  /\ log \in Seq((1..Steps) \X Nat \X Outcomes)

(* No step gets more attempts than it allows.                              *)
Limited == \A i \in 1..Len(log) : 1 <= log[i][2] /\ log[i][2] <= Limit(log[i][1])

Follows(i, s, t) ==
  \/ log[i][3] = "failed" /\ s = log[i][1] /\ t = log[i][2] + 1
  \/ /\ log[i][3] = "fatal" \/ (log[i][3] = "failed" /\ log[i][2] = Limit(log[i][1]))
     /\ s = log[i][1] + 1
     /\ t = 1

(* The steps are tried in order and none is skipped, and one is left only  *)
(* when its attempts are used up or its `while` says so.                   *)
InOrder ==
  /\ Len(log) > 0 => log[1][1] = 1 /\ log[1][2] = 1
  /\ \A i \in 1..(Len(log) - 1) : Follows(i, log[i + 1][1], log[i + 1][2])

(* A success, a defect and an interrupt end the plan.                      *)
Final == \A i \in 1..Len(log) : i < Len(log) => log[i][3] \in {"failed", "fatal"}

(* The plan fails only when no step is left, or to protect partial output. *)
Exhausted == phase = "failed" =>
  LET last == log[Len(log)] IN
    /\ last[3] = "fatal" \/ (last[3] = "failed" /\ last[2] = Limit(last[1]))
    /\ last[1] = Steps \/ (kind = "strict" /\ got)

(* With preventFallbackOnPartialStream, one step has emitted all elements. *)
Protected == kind = "strict" =>
  \A i \in 1..Len(out) : \A j \in 1..Len(log) :
    j >= out[i] => log[j][1] = log[out[i]][1]

Bound == Len(out) < 3
===============================================================================
