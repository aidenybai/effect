------------------------------- MODULE Fiber --------------------------------
(***************************************************************************)
(* One fiber of effect/internal/effect, its interruption mask and its      *)
(* observers.  masked says whether the fiber is in an uninterruptible      *)
(* region, pending whether an interrupt has arrived, and observers what    *)
(* happened to each observer.  One step ends the fiber and calls every     *)
(* waiting observer, since evaluate does both without suspending.          *)
(***************************************************************************)
CONSTANT Observers

VARIABLES masked, pending, exit, observers

vars == <<masked, pending, exit, observers>>

Exits == {"none", "success", "interrupted"}

Init ==
  /\ masked = FALSE
  /\ pending = FALSE
  /\ exit = "none"
  /\ observers = [o \in Observers |-> "new"]

End(result) ==
  /\ exit' = result
  /\ observers' = [o \in Observers |-> IF observers[o] = "waiting" THEN "called" ELSE observers[o]]

Observe(o) ==
  /\ observers[o] = "new"
  /\ observers' = [observers EXCEPT ![o] = IF exit = "none" THEN "waiting" ELSE "called"]
  /\ UNCHANGED <<masked, pending, exit>>

Forget(o) ==
  /\ exit = "none"
  /\ observers[o] = "waiting"
  /\ observers' = [observers EXCEPT ![o] = "removed"]
  /\ UNCHANGED <<masked, pending, exit>>

Interrupt ==
  /\ exit = "none"
  /\ pending' = TRUE
  /\ masked' = masked
  /\ IF masked THEN UNCHANGED <<exit, observers>> ELSE End("interrupted")

Mask ==
  /\ exit = "none"
  /\ ~masked
  /\ masked' = TRUE
  /\ UNCHANGED <<pending, exit, observers>>

Unmask ==
  /\ exit = "none"
  /\ masked
  /\ masked' = FALSE
  /\ pending' = pending
  /\ IF pending THEN End("interrupted") ELSE UNCHANGED <<exit, observers>>

Finish ==
  /\ exit = "none"
  /\ ~pending
  /\ End("success")
  /\ masked' = FALSE
  /\ pending' = pending

Next ==
  \/ \E o \in Observers : Observe(o) \/ Forget(o)
  \/ Interrupt \/ Mask \/ Unmask \/ Finish

(* A fiber doesn't stay in an uninterruptible region forever. *)
Spec == Init /\ [][Next]_vars /\ WF_vars(Unmask)

TypeOK ==
  /\ masked \in BOOLEAN
  /\ pending \in BOOLEAN
  /\ exit \in Exits
  /\ observers \in [Observers -> {"new", "waiting", "removed", "called"}]

(* No observer is left waiting on a fiber that has ended, and none is called before. *)
Notified ==
  \A o \in Observers :
    /\ observers[o] = "waiting" => exit = "none"
    /\ observers[o] = "called" => exit # "none"

(* Outside an uninterruptible region an interrupt ends the fiber at once. *)
Prompt == pending /\ ~masked => exit = "interrupted"

(* An interrupted fiber doesn't succeed. *)
Honest == exit # "none" => (exit = "interrupted" <=> pending)

Inv == TypeOK /\ Notified /\ Prompt /\ Honest

(* A fiber ends once, and an observer that was called or removed isn't called later. *)
EndsOnce == [][exit # "none" => exit' = exit]_vars
CalledOnce ==
  [][\A o \in Observers : observers[o] \in {"called", "removed"} => observers'[o] = observers[o]]_vars

Interrupts == pending ~> exit = "interrupted"
=============================================================================
