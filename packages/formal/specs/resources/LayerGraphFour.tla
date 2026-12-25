--------------------------- MODULE LayerGraphFour ---------------------------
(* LayerGraph for the four layers of LayerGraph.tla.ts: 4 uses 2 and 3, and all three use 1. *)
EXTENDS Integers, TLC

VARIABLES phase, ending

FourLayers == 1 :> {} @@ 2 :> {1} @@ 3 :> {1} @@ 4 :> {1, 2, 3}

P == INSTANCE LayerGraph WITH N <- 4, Needs <- FourLayers

Spec == P!Spec

Inv == P!Inv

CanAlwaysRelease == P!CanAlwaysRelease

ReleasedOnce == P!ReleasedOnce
=============================================================================
