-------------------------- MODULE JwksRemoteTimes ----------------------------
(* The times that JwksRemote.tla.ts uses. *)
EXTENDS Integers

VARIABLES now, keys, until, isFetching, lastAttempt, hasFailed, isClosed, wanted, answer

Remote == INSTANCE JwksRemote WITH Callers <- {1, 2}, Kids <- {"a", "b"}, TimeToLive <- 2, Cooldown <- 1
Spec == Remote!Spec
Inv == Remote!Inv
Bound == now <= 3
=============================================================================
