-------------------------- MODULE GraphqlSocketTwo ---------------------------
(* The operations that GraphqlSocket.tla.ts starts. *)
VARIABLES link, state

Two == INSTANCE GraphqlSocket WITH Operations <- {1, 2}
Spec == Two!Spec
Inv == Two!Inv
=============================================================================
