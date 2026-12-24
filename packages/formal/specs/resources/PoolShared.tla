----------------------------- MODULE PoolShared -----------------------------
(* Pool with items that two borrowers can use at once. *)
CONSTANTS Items, Users, Max, Concurrency

VARIABLES phase, users, broken, closed

P == INSTANCE Pool

Spec == P!Spec

Inv == P!Inv
=============================================================================
