----------------------------- MODULE PubSubOne ------------------------------
(* A PubSub with room for one message. The constants are in PubSubOne.cfg. *)
CONSTANTS Subscribers, Capacity, Unbounded, Strategy, MaxPublished, MaxBatch

VARIABLES published, accepted, pending, gone, active, before, inbox, received, missed, state

P == INSTANCE PubSub

Spec == P!Spec
Inv == P!Inv
DeliversInOrder == P!DeliversInOrder
=============================================================================
