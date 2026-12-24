------------------------------ MODULE ForkTree -------------------------------
(***************************************************************************)
(* Structured concurrency of Effect.forkChild and Effect.forkDetach.  A    *)
(* fiber whose program is over is "closing" while its children end, and    *)
(* asked is the set of fibers that an interrupt has reached.  A run of one *)
(* task can end a child and then its parent, so one step can move several  *)
(* fibers: those in finished end, and those in over run out of program.    *)
(***************************************************************************)
CONSTANTS Fibers, NoFiber

ASSUME NoFiberNotFiber == NoFiber \notin Fibers

VARIABLES state, parent, asked

vars == <<state, parent, asked>>

States == {"new", "running", "closing", "done"}

Init ==
  /\ state = [f \in Fibers |-> "new"]
  /\ parent = [f \in Fibers |-> NoFiber]
  /\ asked = {}

Live(f) == state[f] \in {"running", "closing"}

Children(f) == {c \in Fibers : parent[c] = f}

Fork(owner, child) ==
  /\ state[child] = "new"
  /\ owner # NoFiber => state[owner] = "running"
  /\ state' = [state EXCEPT ![child] = "running"]
  /\ parent' = [parent EXCEPT ![child] = owner]
  /\ asked' = asked

Advance(finished, over, interrupted) ==
  /\ \A f \in finished :
       /\ Live(f)
       /\ \A c \in Children(f) : c \in finished \/ state[c] = "done"
  /\ \A f \in over : state[f] = "running" /\ f \notin finished
  /\ \A f \in interrupted : Live(f)
  /\ state' = [f \in Fibers |->
       IF f \in finished THEN "done" ELSE IF f \in over THEN "closing" ELSE state[f]]
  /\ asked' = asked \cup interrupted \cup {c \in Fibers :
       /\ state[c] # "done"
       /\ parent[c] \in over}
  /\ parent' = parent

Next ==
  \/ \E owner \in Fibers \cup {NoFiber}, child \in Fibers : Fork(owner, child)
  \/ \E finished, over, interrupted \in SUBSET Fibers : Advance(finished, over, interrupted)

(* An interrupted fiber ends its program, and a closing one ends after its last child. *)
End(f) ==
  /\ f \in asked \/ state[f] = "closing"
  /\ Advance({f}, {}, {})

Close(f) == f \in asked /\ Advance({}, {f}, {})

Spec == Init /\ [][Next]_vars /\ \A f \in Fibers : WF_vars(End(f)) /\ WF_vars(Close(f))

TypeOK ==
  /\ state \in [Fibers -> States]
  /\ parent \in [Fibers -> Fibers \cup {NoFiber}]
  /\ asked \in SUBSET Fibers
  /\ \A f \in Fibers : state[f] = "new" => parent[f] = NoFiber

(* A fiber ends after all of its children: none of them leaks. *)
NoLeaks ==
  \A f \in Fibers : state[f] = "done" => \A c \in Children(f) : state[c] = "done"

(* A parent that is over has interrupted each child that still runs. *)
ChildrenAsked ==
  \A f \in Fibers : state[f] = "closing" => \A c \in Children(f) : state[c] = "done" \/ c \in asked

Inv == TypeOK /\ NoLeaks /\ ChildrenAsked

EndsOnce == [][\A f \in Fibers : state[f] = "done" => state'[f] = "done"]_vars

Terminates == \A f \in Fibers : state[f] = "closing" ~> state[f] = "done"
=============================================================================
