------------------------------ MODULE QueueOne ------------------------------
(* A queue with room for one message. The constants are in QueueOne.cfg. *)
CONSTANTS Capacity, Unbounded, Strategy, MaxOffered, MaxBatch

VARIABLES offered, taken, buffer, pending, gone, state

Q == INSTANCE Queue

Spec == Q!Spec
Inv == Q!Inv
DeliversInOrder == Q!DeliversInOrder
TakenForGood == Q!TakenForGood
NothingDiscarded == Q!NothingDiscarded
=============================================================================
