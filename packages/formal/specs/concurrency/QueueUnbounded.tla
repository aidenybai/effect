--------------------------- MODULE QueueUnbounded ---------------------------
(* A queue without a capacity. The constants are in QueueUnbounded.cfg. *)
CONSTANTS Capacity, Unbounded, Strategy, MaxOffered, MaxBatch

VARIABLES offered, taken, buffer, pending, gone, state

Q == INSTANCE Queue

Spec == Q!Spec
Inv == Q!Inv
DeliversInOrder == Q!DeliversInOrder
TakenForGood == Q!TakenForGood
NothingDiscarded == Q!NothingDiscarded
=============================================================================
