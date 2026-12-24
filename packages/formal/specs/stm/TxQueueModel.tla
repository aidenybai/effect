----------------------------- MODULE TxQueueModel -----------------------------
(***************************************************************************)
(* TxQueue for a program that first chooses the strategy of its queue, and *)
(* that offers at most MaxOffers messages.                                 *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Messages, Capacity, MaxOffers

VARIABLES strategy, items, state, accepted, removed

vars == <<strategy, items, state, accepted, removed>>

Queue(s) == INSTANCE TxQueue WITH Strategy <- s

Strategies == {"bounded", "unbounded", "dropping", "sliding"}

Init == strategy = "none" /\ Queue("bounded")!Init

Choose ==
  /\ strategy = "none"
  /\ strategy' \in Strategies
  /\ UNCHANGED <<items, state, accepted, removed>>

Use ==
  /\ \E s \in Strategies : strategy = s /\ Queue(s)!Next
  /\ Len(accepted') <= MaxOffers
  /\ UNCHANGED strategy

Next == Choose \/ Use

Spec == Init /\ [][Next]_vars

Inv == \A s \in Strategies : strategy = s => Queue(s)!Inv
=============================================================================
