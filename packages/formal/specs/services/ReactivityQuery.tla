-------------------------- MODULE ReactivityQuery --------------------------
(***************************************************************************)
(* A query of effect/reactivity/Reactivity, which runs its effect again    *)
(* after each invalidation of its keys.  version counts the invalidations, *)
(* started is the version that the current run can see, and delivered the  *)
(* one that the newest result shows.                                       *)
(***************************************************************************)
EXTENDS Integers

VARIABLES version, status, pending, started, delivered

vars == <<version, status, pending, started, delivered>>

Init ==
  /\ version = 0
  /\ status = "running"
  /\ pending = FALSE
  /\ started = 0
  /\ delivered = -1

Invalidate ==
  /\ version' = version + 1
  /\ status' = IF status = "idle" THEN "running" ELSE status
  /\ pending' = (pending \/ status = "running")
  /\ started' = IF status = "idle" THEN version' ELSE started
  /\ UNCHANGED delivered

Succeed ==
  /\ status = "running"
  /\ delivered' = started
  /\ status' = IF pending THEN "running" ELSE "idle"
  /\ started' = IF pending THEN version ELSE started
  /\ pending' = FALSE
  /\ UNCHANGED version

(* A failure or the end of the scope stops the query for good.             *)
Stop ==
  /\ status' = "stopped"
  /\ pending' = FALSE
  /\ UNCHANGED <<version, started, delivered>>

Next == Invalidate \/ Succeed \/ Stop

Spec == Init /\ [][Next]_vars /\ WF_vars(Succeed)

TypeOK ==
  /\ version \in Nat
  /\ status \in {"running", "idle", "stopped"}
  /\ pending \in BOOLEAN
  /\ started \in 0..version
  /\ delivered \in -1..started

(* An invalidation that a run may have missed always has another run.      *)
Inv ==
  /\ TypeOK
  /\ status = "idle" => delivered = version /\ ~pending
  /\ status = "running" /\ ~pending => started = version

(* A query that is at rest shows every invalidation.                       *)
RestsOnTheNewest == status = "idle" => delivered = version

(* The result of every invalidation arrives, unless the query stops.       *)
Arrives(v) == (version = v) ~> (delivered >= v \/ status = "stopped")

(* The bound of the model.                                                 *)
Small == version < 4
=============================================================================
