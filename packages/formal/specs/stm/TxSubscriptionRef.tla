--------------------------- MODULE TxSubscriptionRef ---------------------------
(***************************************************************************)
(* TxSubscriptionRef: a value and an unbounded TxPubSub of its values.  A  *)
(* write sets the value and publishes it in one step, and a subscription   *)
(* starts with the current value.  published starts with the first value,  *)
(* although nobody can subscribe before it: it is the history of values.   *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Values, Subscribers, FirstValue, MaxWrites

ASSUME FirstValueType == FirstValue \in Values

VARIABLES value, published, start, gone, queue, status

vars == <<value, published, start, gone, queue, status>>

PubSub == INSTANCE TxPubSub WITH
  Messages <- Values, Strategy <- "unbounded", Capacity <- 1, Replay <- 1,
  First <- <<FirstValue>>, isShutdown <- FALSE

Init == value = FirstValue /\ PubSub!Init

Write(v) == value' = v /\ PubSub!Publish(v)

Subscribe(s) == PubSub!Subscribe(s) /\ UNCHANGED value

Take(s) == PubSub!Take(s) /\ UNCHANGED value

Leave(s) == PubSub!Leave(s) /\ UNCHANGED value

Next ==
  \/ \E v \in Values : Write(v)
  \/ \E s \in Subscribers : Subscribe(s) \/ Take(s) \/ Leave(s)

Spec == Init /\ [][Next]_vars

CurrentIsLast == value = published[Len(published)]

(* What a subscriber got and will get is every value of the ref, without a *)
(* gap, from the one that was current when it subscribed.                  *)
SeesEveryValue ==
  \A s \in Subscribers : PubSub!IsOpen(s) =>
    /\ start[s] < Len(published)
    /\ gone[s] \o queue[s] = SubSeq(published, start[s] + 1, Len(published))

(* A subscriber that took everything knows the current value. *)
UpToDate ==
  \A s \in Subscribers : PubSub!IsOpen(s) /\ queue[s] = <<>> =>
    gone[s] # <<>> /\ gone[s][Len(gone[s])] = value

Inv == PubSub!Inv /\ CurrentIsLast /\ SeesEveryValue /\ UpToDate

(* Bounds the runs of TLC. *)
FewWrites == Len(published) <= MaxWrites
=============================================================================
