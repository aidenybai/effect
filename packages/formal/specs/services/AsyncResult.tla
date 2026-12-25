----------------------------- MODULE AsyncResult -----------------------------
(* The combinators of AsyncResult. A failure remembers the last success.     *)

None == [tag |-> "None"]

Initial(waiting) == [tag |-> "Initial", waiting |-> waiting]
Success(value, waiting, time) ==
  [tag |-> "Success", value |-> value, waiting |-> waiting, time |-> time]
Failure(cause, waiting, previous) ==
  [tag |-> "Failure", cause |-> cause, waiting |-> waiting, previous |-> previous]

Initials == [tag: {"Initial"}, waiting: BOOLEAN]
Successes(A, Time) == [tag: {"Success"}, value: A, waiting: BOOLEAN, time: Time]
Failures(A, E, Time) ==
  [tag: {"Failure"}, cause: E, waiting: BOOLEAN, previous: Successes(A, Time) \cup {None}]
Results(A, E, Time) == Initials \cup Successes(A, Time) \cup Failures(A, E, Time)

MapSuccess(f, r) == Success(f[r.value], r.waiting, r.time)

Map(f, r) ==
  CASE r.tag = "Initial" -> r
    [] r.tag = "Success" -> MapSuccess(f, r)
    [] r.tag = "Failure" ->
         Failure(r.cause, r.waiting, IF r.previous = None THEN None ELSE MapSuccess(f, r.previous))

(* Here f gets the whole success, because it can keep its flag and time. *)
OnlySuccess(r) == IF r.tag = "Success" THEN r ELSE None

FlatMap(f, r) ==
  CASE r.tag = "Initial" -> r
    [] r.tag = "Success" -> f[r]
    [] r.tag = "Failure" ->
         Failure(r.cause, r.waiting, IF r.previous = None THEN None ELSE OnlySuccess(f[r.previous]))

(* The success to show: the current or the last one. *)
Last(r) ==
  CASE r.tag = "Initial" -> None
    [] r.tag = "Success" -> r
    [] r.tag = "Failure" -> r.previous

FailureWithPrevious(cause, waiting, previous) ==
  Failure(cause, waiting, IF previous = None THEN None ELSE Last(previous))

Waiting(r) == [r EXCEPT !.waiting = TRUE]
=============================================================================
