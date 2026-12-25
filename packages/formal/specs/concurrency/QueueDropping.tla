--------------------------- MODULE QueueDropping ---------------------------
(* A queue that drops new messages when it is full. The constants are in QueueDropping.cfg. *)
CONSTANTS Capacity, Unbounded, Strategy, MaxOffered, MaxBatch

VARIABLES offered, taken, buffer, pending, gone, state

Q == INSTANCE Queue

Spec == Q!Spec
Inv == Q!Inv
DeliversInOrder == Q!DeliversInOrder
TakenForGood == Q!TakenForGood
NothingDiscarded == Q!NothingDiscarded
=============================================================================
