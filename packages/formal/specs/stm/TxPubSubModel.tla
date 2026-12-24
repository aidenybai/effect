----------------------------- MODULE TxPubSubModel -----------------------------
(***************************************************************************)
(* TxPubSub for a program that first chooses the strategy, and that        *)
(* publishes at most MaxPublished messages.                                *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Messages, Subscribers, Capacity, MaxPublished

VARIABLES strategy, published, start, gone, queue, status, isShutdown

vars == <<strategy, published, start, gone, queue, status, isShutdown>>

PubSub(s) == INSTANCE TxPubSub WITH Strategy <- s, Replay <- 0, First <- <<>>

Strategies == {"bounded", "unbounded", "dropping", "sliding"}

Init == strategy = "none" /\ PubSub("bounded")!Init

Choose ==
  /\ strategy = "none"
  /\ strategy' \in Strategies
  /\ UNCHANGED <<published, start, gone, queue, status, isShutdown>>

Use ==
  /\ \E s \in Strategies : strategy = s /\ PubSub(s)!Next
  /\ Len(published') <= MaxPublished
  /\ UNCHANGED strategy

Next == Choose \/ Use

Spec == Init /\ [][Next]_vars

Inv == \A s \in Strategies : strategy = s => PubSub(s)!Inv
=============================================================================
