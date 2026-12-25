--------------------------- MODULE ManagedRuntime ---------------------------
(***************************************************************************)
(* What effect/ManagedRuntime promises about its layer and the effects it  *)
(* runs.  The layer is built for the first run, all runs share it, and     *)
(* disposal releases it when the last run has ended.  Next says what may   *)
(* happen in one turn.                                                     *)
(***************************************************************************)
CONSTANT Runs

VARIABLES layer, run, disposed

vars == <<layer, run, disposed>>

LayerPhases == {"new", "building", "built", "failed", "released"}

RunPhases == {"new", "waiting", "running", "done", "failed"}

Init ==
  /\ layer = "new"
  /\ run = [r \in Runs |-> "new"]
  /\ disposed = FALSE

BuildStep ==
  /\ layer = "new" => layer' \in {"new", "building"} /\ (disposed => layer' = "new")
  /\ layer = "building" => layer' \in {"building", "built", "failed"}
  /\ layer = "building" /\ layer' = "built" => ~disposed'
  /\ layer = "built" => layer' \in {"built", "released"}
  /\ layer \in {"failed", "released"} => layer' = layer
  /\ layer = "built" /\ layer' = "released" => disposed' /\ \A r \in Runs : run'[r] # "running"

RunStep(r) ==
  /\ run[r] = "waiting" => run'[r] \in {"waiting", "running", "failed"}
  /\ run[r] = "running" => run'[r] \in {"running", "done", "failed"}
  /\ run[r] \in {"done", "failed"} => run'[r] = run[r]
  /\ run[r] = "new" => run'[r] # "done"
  /\ run'[r] = "running" /\ run[r] # "running" => layer' = "built" /\ ~disposed'
  /\ run'[r] = "waiting" => layer' = "building"

Next ==
  /\ layer' \in LayerPhases
  /\ run' \in [Runs -> RunPhases]
  /\ disposed' \in BOOLEAN
  /\ disposed => disposed'
  /\ BuildStep
  /\ \A r \in Runs : RunStep(r)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ layer \in LayerPhases
  /\ run \in [Runs -> RunPhases]
  /\ disposed \in BOOLEAN

(* No effect runs without the services of the layer. *)
RunsWithServices == \A r \in Runs : run[r] = "running" => layer = "built"

NobodyWaitsForNothing == \A r \in Runs : run[r] = "waiting" => layer = "building"

KeptUntilDisposed == layer = "released" => disposed

Inv == TypeOK /\ RunsWithServices /\ NobodyWaitsForNothing /\ KeptUntilDisposed

BuiltOnce == [][layer # "new" => layer' # "new" /\ (layer = "released" => layer' = "released")]_vars

(* Nothing starts to run after the disposal. *)
NothingStartsAfterDisposal ==
  [][disposed => \A r \in Runs : run[r] # "running" => run'[r] # "running"]_vars
=============================================================================
