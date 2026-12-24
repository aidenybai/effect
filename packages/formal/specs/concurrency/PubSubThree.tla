---------------------------- MODULE PubSubThree -----------------------------
(* A PubSub with room for three messages, which is no power of two. The constants are in PubSubThree.cfg. *)
CONSTANTS Subscribers, Capacity, Unbounded, Strategy, MaxPublished, MaxBatch

VARIABLES published, accepted, pending, gone, active, before, inbox, received, missed, state

P == INSTANCE PubSub

Spec == P!Spec
Inv == P!Inv
DeliversInOrder == P!DeliversInOrder
=============================================================================
