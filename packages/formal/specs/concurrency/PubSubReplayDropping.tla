------------------------ MODULE PubSubReplayDropping ------------------------
(* A dropping PubSub, which refuses new messages when it is full. The constants are in PubSubReplayDropping.cfg. *)
CONSTANTS Subscribers, Capacity, Replay, Sliding, MaxAccepted

VARIABLES accepted, active, start, replay, live, received, missed

P == INSTANCE PubSubReplay

Spec == P!Spec
Inv == P!Inv
Bounded == P!Bounded
=============================================================================
