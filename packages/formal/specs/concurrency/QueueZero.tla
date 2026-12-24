----------------------------- MODULE QueueZero -----------------------------
(* A queue that holds no messages: each one goes from producer to consumer. The constants are in QueueZero.cfg. *)
CONSTANTS Capacity, Unbounded, Strategy, MaxOffered, MaxBatch

VARIABLES offered, taken, buffer, pending, gone, state

Q == INSTANCE Queue

Spec == Q!Spec
Inv == Q!Inv
DeliversInOrder == Q!DeliversInOrder
TakenForGood == Q!TakenForGood
NothingDiscarded == Q!NothingDiscarded
=============================================================================
