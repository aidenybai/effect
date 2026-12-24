---------------------------- MODULE AtomIdleTimes ----------------------------
(* Two atoms that live for 1 and 3 ticks, with timers every 2 ticks. *)
EXTENDS Integers

CONSTANT Limit

VARIABLES now, state, since, due

Idle == INSTANCE AtomIdle WITH
  Atom <- {"short", "long"},
  Ttl <- [a \in {"short", "long"} |-> IF a = "short" THEN 1 ELSE 3],
  Resolution <- 2,
  Steps <- {1, 2}

Start == now = 0 /\ Idle!Init
Spec == Start /\ [][Idle!Next]_Idle!vars
Bound == now <= Limit

Inv == Idle!Inv
KeptLongEnough == Idle!KeptLongEnough
=============================================================================
