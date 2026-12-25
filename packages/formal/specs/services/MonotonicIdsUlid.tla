-------------------------- MODULE MonotonicIdsUlid ---------------------------
(* The limits that MonotonicIds.tla.ts uses. *)
EXTENDS Integers

VARIABLES time, count

Ulid == INSTANCE MonotonicIds WITH MaxTime <- 2, MaxCount <- 7, Seeds <- {0, 6, 7}
Spec == Ulid!Spec
TypeOK == Ulid!TypeOK
=============================================================================
