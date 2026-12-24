--------------------------- MODULE PubSubSliding ----------------------------
(* A PubSub that drops old messages when it is full. The constants are in PubSubSliding.cfg. *)
CONSTANTS Subscribers, Capacity, Unbounded, Strategy, MaxPublished, MaxBatch

VARIABLES published, accepted, pending, gone, active, before, inbox, received, missed, state

P == INSTANCE PubSub

Spec == P!Spec
Inv == P!Inv
DeliversInOrder == P!DeliversInOrder
=============================================================================
