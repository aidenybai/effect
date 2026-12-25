------------------------------- MODULE TxPubSub -------------------------------
(***************************************************************************)
(* TxPubSub, where each operation is one transaction.  published, start    *)
(* and gone are history: every message in the order of publishing, how     *)
(* many of them a subscriber doesn't get because it came too late, and the *)
(* messages that left its queue, by a take, an eviction or the end of its  *)
(* subscription.  A subscriber first gets the last Replay messages: 0 for  *)
(* TxPubSub, and 1 for TxSubscriptionRef, which is a TxPubSub of values.   *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Messages, Subscribers, Strategy, Capacity, Replay, First

ASSUME StrategyType == Strategy \in {"bounded", "unbounded", "dropping", "sliding"}
ASSUME CapacityType == Capacity \in Nat \ {0}
ASSUME ReplayType == Replay \in Nat /\ (Strategy # "unbounded" => Replay <= Capacity)
ASSUME FirstType == First \in Seq(Messages) /\ Replay <= Len(First)

VARIABLES published, start, gone, queue, status, isShutdown

vars == <<published, start, gone, queue, status, isShutdown>>

Init ==
  /\ published = First
  /\ start = [s \in Subscribers |-> 0]
  /\ gone = [s \in Subscribers |-> <<>>]
  /\ queue = [s \in Subscribers |-> <<>>]
  /\ status = [s \in Subscribers |-> "new"]
  /\ isShutdown = FALSE

IsOpen(s) == status[s] = "open"

HasRoom(s) == Strategy = "unbounded" \/ Len(queue[s]) < Capacity

(* Every subscriber gets the message in the same step.  A bounded one waits *)
(* until all have room, a dropping one skips the full subscribers.          *)
Publish(m) ==
  /\ ~isShutdown
  /\ Strategy = "bounded" => \A s \in Subscribers : IsOpen(s) => HasRoom(s)
  /\ published' = Append(published, m)
  /\ queue' = [s \in Subscribers |->
       IF ~IsOpen(s) THEN queue[s]
       ELSE IF HasRoom(s) THEN Append(queue[s], m)
       ELSE IF Strategy = "sliding" THEN Append(Tail(queue[s]), m)
       ELSE queue[s]]
  /\ gone' = [s \in Subscribers |->
       IF IsOpen(s) /\ ~HasRoom(s) /\ Strategy = "sliding"
       THEN Append(gone[s], Head(queue[s]))
       ELSE gone[s]]
  /\ UNCHANGED <<start, status>>
  /\ isShutdown' = isShutdown

Subscribe(s) ==
  /\ status[s] = "new"
  /\ status' = [status EXCEPT ![s] = "open"]
  /\ start' = [start EXCEPT ![s] = Len(published) - Replay]
  /\ queue' = [queue EXCEPT ![s] = SubSeq(published, Len(published) - Replay + 1, Len(published))]
  /\ UNCHANGED <<published, gone>>
  /\ isShutdown' = isShutdown

Take(s) ==
  /\ queue[s] # <<>>
  /\ queue' = [queue EXCEPT ![s] = Tail(@)]
  /\ gone' = [gone EXCEPT ![s] = Append(@, Head(queue[s]))]
  /\ UNCHANGED <<published, start, status>>
  /\ isShutdown' = isShutdown

(* The scope of a subscription closes. *)
Leave(s) ==
  /\ IsOpen(s)
  /\ status' = [status EXCEPT ![s] = "closed"]
  /\ queue' = [queue EXCEPT ![s] = <<>>]
  /\ gone' = [gone EXCEPT ![s] = @ \o queue[s]]
  /\ UNCHANGED <<published, start>>
  /\ isShutdown' = isShutdown

(* A later subscriber gets an open queue in which nothing arrives. *)
Shutdown ==
  /\ ~isShutdown
  /\ isShutdown' = TRUE
  /\ status' = [s \in Subscribers |-> IF IsOpen(s) THEN "closed" ELSE status[s]]
  /\ queue' = [s \in Subscribers |-> <<>>]
  /\ gone' = [s \in Subscribers |-> gone[s] \o queue[s]]
  /\ UNCHANGED <<published, start>>

Next ==
  \/ \E m \in Messages : Publish(m)
  \/ \E s \in Subscribers : Subscribe(s) \/ Take(s) \/ Leave(s)
  \/ Shutdown

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ published \in Seq(Messages)
  /\ start \in [Subscribers -> Nat]
  /\ gone \in [Subscribers -> Seq(Messages)]
  /\ queue \in [Subscribers -> Seq(Messages)]
  /\ status \in [Subscribers -> {"new", "open", "closed"}]
  /\ isShutdown \in BOOLEAN

StartsInPast == Replay <= Len(published) /\ \A s \in Subscribers : start[s] <= Len(published)

Since(s) == SubSeq(published, start[s] + 1, Len(published))

(* Messages reach every subscriber in the one order of publishing, without *)
(* a gap, from the moment at which it subscribed.                          *)
NoGap ==
  Strategy # "dropping" => \A s \in Subscribers : IsOpen(s) => gone[s] \o queue[s] = Since(s)

Bounded ==
  Strategy # "unbounded" => \A s \in Subscribers : Len(queue[s]) <= Capacity

OnlyOpenHolds ==
  \A s \in Subscribers :
    /\ ~IsOpen(s) => queue[s] = <<>>
    /\ status[s] = "new" => gone[s] = <<>>

Inv == TypeOK /\ StartsInPast /\ NoGap /\ Bounded /\ OnlyOpenHolds

(* A dropping subscriber misses a message only while it is full. *)
DropsOnlyWhenFull ==
  [][\A m \in Messages : published' = Append(published, m) =>
       \A s \in Subscribers : IsOpen(s) /\ HasRoom(s) => queue'[s] = Append(queue[s], m)]_vars

PublishesNothingOnceShutdown == [][isShutdown => isShutdown' /\ published' = published]_vars
=============================================================================
