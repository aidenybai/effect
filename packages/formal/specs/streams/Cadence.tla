-------------------------------- MODULE Cadence -------------------------------
(***************************************************************************)
(* When Effect.repeat, Effect.retry and Effect.schedule run an effect      *)
(* again under Schedule.spaced, fixed and windowed, with a limit on the    *)
(* number of recurrences.  Repeat and retry run it once before they ask    *)
(* the schedule, and schedule asks first.                                  *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Interval, Times

ASSUME Constants == Interval \in Nat \ {0} /\ Times \in Nat

VARIABLES
  op,
  mode,
  phase,
  base,       (* when the schedule was asked for the first time            *)
  steps,      (* how often it has answered with a delay                    *)
  at,         (* the start of the run that is active, or the next one      *)
  runs        (* the start and the end of every run that has ended         *)

vars == <<op, mode, phase, base, steps, at, runs>>

Init ==
  /\ op = "none"
  /\ mode = "none"
  /\ phase = "idle"
  /\ base = 0
  /\ steps = 0
  /\ at = 0
  /\ runs = <<>>

(* The first boundary behind `end`.                                        *)
Boundary(from, end, next) ==
  /\ \E k \in 1..(end - from + 1) : next = from + k * Interval
  /\ end < next
  /\ next <= end + Interval

(* A fixed schedule that is behind recurs at once, and one that isn't      *)
(* waits for a boundary, so it never replays the ones that it missed.      *)
Due(m, from, end, next) ==
  CASE m = "spaced" -> next = end + Interval
    [] m = "windowed" -> Boundary(from, end, next)
    [] m = "fixed" ->
         IF steps > 0 /\ end > at + Interval THEN next = end ELSE Boundary(from, end, next)

(* The schedule is asked at `end`.                                         *)
Ask(m, end) ==
  /\ base' = IF steps = 0 THEN end ELSE base
  /\ IF steps = Times
     THEN phase' = "exhausted" /\ UNCHANGED <<steps, at>>
     ELSE /\ steps' = steps + 1
          /\ \E next \in end..(end + Interval) :
               /\ Due(m, base', end, next)
               /\ at' = next
               /\ phase' = IF next = end THEN "running" ELSE "waiting"

Start(o, m) ==
  /\ phase = "idle"
  /\ op' = o
  /\ mode' = m
  /\ UNCHANGED runs
  /\ IF o = "schedule"
     THEN Ask(m, 0)
     ELSE phase' = "running" /\ UNCHANGED <<base, steps, at>>

Finish(cost) ==
  /\ phase = "running"
  /\ runs' = Append(runs, <<at, at + cost>>)
  /\ Ask(mode, at + cost)
  /\ UNCHANGED <<op, mode>>

(* The run ends the loop: a success for retry, and a failure for others.   *)
Quit(cost) ==
  /\ phase = "running"
  /\ runs' = Append(runs, <<at, at + cost>>)
  /\ phase' = "quit"
  /\ UNCHANGED <<op, mode, base, steps, at>>

Wake ==
  /\ phase = "waiting"
  /\ phase' = "running"
  /\ UNCHANGED <<op, mode, base, steps, at, runs>>

Interrupt ==
  /\ phase \in {"running", "waiting"}
  /\ phase' = "interrupted"
  /\ UNCHANGED <<op, mode, base, steps, at, runs>>

CONSTANT MaxCost

Next ==
  \/ \E o \in {"repeat", "retry", "schedule"}, m \in {"spaced", "fixed", "windowed"} : Start(o, m)
  \/ \E cost \in 0..MaxCost : Finish(cost) \/ Quit(cost)
  \/ Wake
  \/ Interrupt

Spec == Init /\ [][Next]_vars

(* The runs in front of the first question.                                *)
Lead == IF op = "schedule" THEN 0 ELSE 1

TypeOK ==
  /\ op \in {"none", "repeat", "retry", "schedule"}
  /\ mode \in {"none", "spaced", "fixed", "windowed"}
  /\ phase \in {"idle", "running", "waiting", "exhausted", "quit", "interrupted"}
  /\ base \in Nat
  /\ steps \in 0..Times
  /\ at \in Nat
  /\ runs \in Seq(Nat \X Nat)

(* `times: n` runs a repeated effect at most n + 1 times.                  *)
Limited == Len(runs) <= Times + Lead

(* Starts never lie in front of the end of the run before.                 *)
Sequential == \A i \in 1..Len(runs) :
  runs[i][1] <= runs[i][2] /\ (i < Len(runs) => runs[i][2] <= runs[i + 1][1])

Spaced == mode = "spaced" =>
  \A i \in 1..(Len(runs) - 1) : runs[i + 1][1] = runs[i][2] + Interval

OnGrid(s) == \E k \in 0..s : s = base + k * Interval

Windowed == mode = "windowed" =>
  \A i \in 1..Len(runs) : i > Lead =>
    /\ OnGrid(runs[i][1])
    /\ i > 1 => runs[i - 1][2] < runs[i][1] /\ runs[i][1] <= runs[i - 1][2] + Interval

Fixed == mode = "fixed" =>
  \A i \in 1..Len(runs) : i > Lead =>
    \/ OnGrid(runs[i][1]) /\ (i > 1 => runs[i][1] <= runs[i - 1][2] + Interval)
    \/ /\ i > 1
       /\ runs[i][1] = runs[i - 1][2]
       /\ runs[i - 1][2] > runs[i - 1][1] + Interval

(* As long as every run is shorter than the interval, the k-th recurrence  *)
(* starts exactly k intervals behind the base: delays don't add up.        *)
Short(n) == \A i \in 1..n : i > Lead => runs[i][2] < runs[i][1] + Interval

NoDrift == mode \in {"fixed", "windowed"} =>
  \A i \in 1..Len(runs) : i > Lead /\ Short(i - 1) =>
    runs[i][1] = base + (i - Lead) * Interval

Bound == Len(runs) <= Times + 1
===============================================================================
