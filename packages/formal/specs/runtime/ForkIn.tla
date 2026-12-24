------------------------------- MODULE ForkIn --------------------------------
(***************************************************************************)
(* Fibers that a scope owns: Effect.forkIn, Effect.forkScoped and          *)
(* Fiber.runIn.  Closing the scope interrupts each fiber that it owns and  *)
(* waits for it, except for the fiber that runs the close.  closer is that *)
(* fiber, or Outside.  A run of one task can end several fibers and then   *)
(* the close, so one step does as well.                                    *)
(***************************************************************************)
CONSTANTS Fibers, Outside

ASSUME OutsideNotFiber == Outside \notin Fibers

VARIABLES scope, closer, state, asked

vars == <<scope, closer, state, asked>>

Init ==
  /\ scope = "open"
  /\ closer = Outside
  /\ state = [f \in Fibers |-> "new"]
  /\ asked = {}

(* A scope that isn't open anymore gets a fiber that never starts. *)
Fork(f) ==
  /\ state[f] = "new"
  /\ state' = [state EXCEPT ![f] = IF scope = "open" THEN "running" ELSE "done"]
  /\ asked' = IF scope = "open" THEN asked ELSE asked \cup {f}
  /\ UNCHANGED <<scope, closer>>

Quiet(who, states) == \A f \in Fibers : f = who \/ states[f] # "running"

Run(finished, interrupted) ==
  /\ \A f \in finished \cup interrupted : state[f] = "running"
  /\ state' = [f \in Fibers |-> IF f \in finished THEN "done" ELSE state[f]]
  /\ asked' = asked \cup interrupted

Advance(finished, interrupted) ==
  /\ Run(finished, interrupted)
  /\ closer' = closer
  /\ \/ scope' = scope
     \/ scope = "closing" /\ Quiet(closer, state') /\ scope' = "closed"

Close(who, finished, interrupted) ==
  /\ scope = "open"
  /\ who # Outside => state[who] = "running"
  /\ closer' = who
  /\ Run(finished, interrupted)
  /\ scope' = IF Quiet(who, state') THEN "closed" ELSE "closing"

Next ==
  \/ \E f \in Fibers : Fork(f)
  \/ \E finished, interrupted \in SUBSET Fibers :
       \/ Advance(finished, interrupted)
       \/ \E who \in Fibers \cup {Outside} : Close(who, finished, interrupted)

(* The close interrupts what still runs, and an interrupted fiber ends. *)
Ask(f) == scope = "closing" /\ f # closer /\ f \notin asked /\ Advance({}, {f})
End(f) == f \in asked /\ Advance({f}, {})
Finish == scope = "closing" /\ Advance({}, {}) /\ scope' = "closed"

Spec ==
  /\ Init /\ [][Next]_vars
  /\ \A f \in Fibers : WF_vars(Ask(f)) /\ WF_vars(End(f))
  /\ WF_vars(Finish)

TypeOK ==
  /\ scope \in {"open", "closing", "closed"}
  /\ closer \in Fibers \cup {Outside}
  /\ state \in [Fibers -> {"new", "running", "done"}]
  /\ asked \in SUBSET Fibers

(* A closed scope leaves no fiber running but the one that closed it. *)
NoEscape == scope = "closed" => Quiet(closer, state)

Inv == TypeOK /\ NoEscape

StaysClosed == [][scope = "closed" => scope' = "closed"]_vars

Closes == scope = "closing" ~> scope = "closed"
=============================================================================
