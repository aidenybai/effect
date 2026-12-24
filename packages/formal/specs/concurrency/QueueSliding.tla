---------------------------- MODULE QueueSliding ----------------------------
(* A queue that drops old messages when it is full. The constants are in QueueSliding.cfg. *)
CONSTANTS Capacity, Unbounded, Strategy, MaxOffered, MaxBatch

VARIABLES offered, taken, buffer, pending, gone, state

Q == INSTANCE Queue

Spec == Q!Spec
Inv == Q!Inv
DeliversInOrder == Q!DeliversInOrder
TakenForGood == Q!TakenForGood
NothingDiscarded == Q!NothingDiscarded
=============================================================================
