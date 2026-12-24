----------------------------- MODULE LayerGraph -----------------------------
(***************************************************************************)
(* In what order effect/Layer opens and releases the layers of one graph.  *)
(* Needs[l] are the layers that l is provided with.  A layer can only be   *)
(* provided with layers that were made before it, so they have smaller     *)
(* numbers.  ending says that the build failed, or that its scope closes.  *)
(* Next says what each layer may do in one turn.                           *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS N, Needs

Layers == 1..N

ASSUME GraphType ==
  /\ N \in Nat
  /\ Needs \in [Layers -> SUBSET Layers]
  /\ \A l \in Layers : \A d \in Needs[l] : d < l

VARIABLES phase, ending

vars == <<phase, ending>>

Phases == {"new", "open", "released"}

Init ==
  /\ phase = [l \in Layers |-> "new"]
  /\ ending = FALSE

(* Everything that uses l was released, or never opened. *)
IsUnused(l) == \A k \in Layers : l \in Needs[k] => phase'[k] # "open"

Lifetime(l) ==
  /\ phase[l] = "released" => phase'[l] = "released"
  /\ phase[l] = "open" => phase'[l] # "new"
  /\ phase'[l] = "released" /\ phase[l] # "released" => ending' /\ IsUnused(l)
  /\ phase'[l] = "open" /\ phase[l] = "new" => \A d \in Needs[l] : phase'[d] = "open"

Next ==
  /\ phase' \in [Layers -> Phases]
  /\ ending' \in BOOLEAN
  /\ ending => ending'
  /\ \A l \in Layers : Lifetime(l)

Spec == Init /\ [][Next]_vars

TypeOK == phase \in [Layers -> Phases] /\ ending \in BOOLEAN

(* While a layer is open, so is everything it was provided with. *)
DependenciesAreOpen ==
  \A l \in Layers : phase[l] = "open" => \A d \in Needs[l] : phase[d] = "open"

KeptWhileRunning == \A l \in Layers : phase[l] = "released" => ending

Inv == TypeOK /\ DependenciesAreOpen /\ KeptWhileRunning

ReleasedOnce == [][\A l \in Layers : phase[l] = "released" => phase'[l] = "released"]_vars

(* The next layer to release: nothing that is open uses it. *)
IsLast(l) == phase[l] = "open" /\ \A k \in Layers : l \in Needs[k] => phase[k] # "open"

(* The order never blocks: some open layer can always be released next. *)
CanAlwaysRelease == (\E l \in Layers : phase[l] = "open") => \E l \in Layers : IsLast(l)
=============================================================================
