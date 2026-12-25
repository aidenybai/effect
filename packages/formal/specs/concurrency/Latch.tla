------------------------------- MODULE Latch --------------------------------
(***************************************************************************)
(* effect/Latch. `open` and `release` wake the fibers that wait at that    *)
(* moment with one scheduled task, `openUnsafe` wakes them at once.        *)
(*                                                                         *)
(*   isOpen    whether a fiber can pass without waiting                    *)
(*   waiting   fibers that wait for an `open` or a `release`               *)
(*   waking    fibers that the scheduled task will resume                  *)
(*   passed    fibers that went on                                         *)
(*   calls     how many times waiting fibers were let go                   *)
(*   since[f]  the value of `calls` when f arrived                         *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Fibers, MaxCalls

ASSUME ConstantTypes == MaxCalls \in Nat

VARIABLES isOpen, waiting, waking, passed, calls, since

vars == <<isOpen, waiting, waking, passed, calls, since>>

Arrived == DOMAIN since

Init ==
  /\ isOpen \in BOOLEAN
  /\ waiting = {} /\ waking = {} /\ passed = {}
  /\ calls = 0
  /\ since = [f \in {} |-> 0]

Await(f) ==
  /\ f \notin Arrived
  /\ since' = [g \in Arrived \cup {f} |-> IF g = f THEN calls ELSE since[g]]
  /\ IF isOpen
     THEN passed' = passed \cup {f} /\ waiting' = waiting
     ELSE waiting' = waiting \cup {f} /\ passed' = passed
  /\ UNCHANGED <<isOpen, waking, calls>>

(* `open` when o is TRUE, and `release` when it is FALSE. *)
LetGo(o) ==
  /\ ~isOpen
  /\ isOpen' = o
  /\ waking' = waking \cup waiting
  /\ waiting' = {}
  /\ calls' = calls + 1
  /\ UNCHANGED <<passed, since>>

OpenUnsafe ==
  /\ ~isOpen
  /\ isOpen' = TRUE
  /\ passed' = passed \cup waiting \cup waking
  /\ waiting' = {} /\ waking' = {}
  /\ calls' = calls + 1
  /\ UNCHANGED since

Close ==
  /\ isOpen
  /\ isOpen' = FALSE
  /\ UNCHANGED <<waiting, waking, passed, calls, since>>

(* The scheduled task runs. *)
Wake ==
  /\ passed' = passed \cup waking
  /\ waking' = {}
  /\ UNCHANGED <<isOpen, waiting, calls, since>>

Interrupt(f) ==
  /\ f \in waiting \cup waking
  /\ waiting' = waiting \ {f} /\ waking' = waking \ {f}
  /\ UNCHANGED <<isOpen, passed, calls, since>>

Next ==
  \/ \E f \in Fibers : Await(f) \/ Interrupt(f)
  \/ calls < MaxCalls /\ (OpenUnsafe \/ \E o \in BOOLEAN : LetGo(o))
  \/ Close
  \/ Wake

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(Wake)

-----------------------------------------------------------------------------

TypeOK ==
  /\ isOpen \in BOOLEAN
  /\ calls \in Nat
  /\ since \in [Arrived -> Nat]
  /\ waiting \cup waking \cup passed \subseteq Arrived
  /\ waiting \cap waking = {} /\ (waiting \cup waking) \cap passed = {}

NobodyWaitsAtAnOpenLatch == isOpen => waiting = {}

(* Nobody waits who was there at an `open` or a `release`. *)
NobodyLeftBehind == \A f \in waiting : since[f] = calls

(* A fiber that waited goes on only after an `open` or a `release`. *)
NobodyEarly == \A f \in waking : since[f] < calls

Inv == TypeOK /\ NobodyWaitsAtAnOpenLatch /\ NobodyLeftBehind /\ NobodyEarly

(* A fiber goes on while the latch is open, or after it was let go. *)
PassesProperly ==
  [][\A f \in passed' \ passed : isOpen' \/ since'[f] < calls']_vars

Progress == \A f \in Fibers : f \in waking ~> ~(f \in waking)
=============================================================================
