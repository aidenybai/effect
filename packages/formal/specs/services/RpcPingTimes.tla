---------------------------- MODULE RpcPingTimes -----------------------------
(* The times that RpcPing.tla.ts uses. *)
EXTENDS Integers

VARIABLES now, next, lastSeen, isAwaiting, isDead

Ping == INSTANCE RpcPing WITH Interval <- 2, Timeout <- 3
Spec == Ping!Spec
Inv == Ping!Inv
Bound == now <= 9
=============================================================================
