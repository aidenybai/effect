-------------------------------- MODULE Pull --------------------------------
(***************************************************************************)
(* effect/Pull and effect/Take. A pull succeeds with a value, or fails     *)
(* with a cause: a sequence of reasons, where a `Done` reason says that    *)
(* there is nothing left. An outcome is what a consumer has to handle:     *)
(* a value, the end, or a failure with the places of the reasons in the    *)
(* cause that are left of it.                                              *)
(***************************************************************************)
EXTENDS Integers

Reasons == [kind : {"done", "fail", "die", "interrupt"}, value : Nat]

Causes == UNION {[1 .. n -> Reasons] : n \in Nat}

IsDone(cause, i) == cause[i].kind = "done"

(* A failure that a consumer must not miss. *)
IsReal(cause, i) == cause[i].kind \in {"fail", "die"}

HasDone(cause) == \E i \in DOMAIN cause : IsDone(cause, i)

HasReal(cause) == \E i \in DOMAIN cause : IsReal(cause, i)

FirstDone(cause) ==
  CHOOSE i \in DOMAIN cause :
    IsDone(cause, i) /\ \A j \in DOMAIN cause : IsDone(cause, j) => i <= j

End(value) == [kind |-> "end", value |-> value, reasons |-> {}]

Failure(reasons) == [kind |-> "failure", value |-> 0, reasons |-> reasons]

Value(value) == [kind |-> "value", value |-> value, reasons |-> {}]

(* `filterDone` and `doneExitFromCause`. *)
FilterDone(cause) ==
  IF HasDone(cause) /\ ~HasReal(cause)
  THEN End(cause[FirstDone(cause)].value)
  ELSE Failure({i \in DOMAIN cause : ~IsDone(cause, i)})

(* `matchEffect` handles the outcome of a pull with one of three functions,  *)
(* and `catchDone` handles the end only.                                     *)
Match(outcome, onValue(_), onEnd(_), onFailure(_)) ==
  CASE outcome.kind = "value" -> onValue(outcome.value)
    [] outcome.kind = "end" -> onEnd(outcome.value)
    [] outcome.kind = "failure" -> onFailure(outcome.reasons)

(* `Take.toPull`. A take is a batch, or an exit that ends the stream. *)
Takes ==
  [kind : {"batch", "success"}, value : Nat] \cup [kind : {"failure"}, cause : Causes]

ToPull(take) ==
  CASE take.kind = "batch" -> Value(take.value)
    [] take.kind = "success" -> FilterDone([i \in 1 .. 1 |-> [kind |-> "done", value |-> take.value]])
    [] take.kind = "failure" -> FilterDone(take.cause)
=============================================================================
