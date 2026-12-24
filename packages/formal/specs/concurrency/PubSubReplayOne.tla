-------------------------- MODULE PubSubReplayOne ---------------------------
(* A sliding PubSub with room for one message. The constants are in PubSubReplayOne.cfg. *)
CONSTANTS Subscribers, Capacity, Replay, Sliding, MaxAccepted

VARIABLES accepted, active, start, replay, live, received, missed

P == INSTANCE PubSubReplay

Spec == P!Spec
Inv == P!Inv
Bounded == P!Bounded
=============================================================================
