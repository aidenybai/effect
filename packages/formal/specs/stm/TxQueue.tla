-------------------------------- MODULE TxQueue --------------------------------
(***************************************************************************)
(* TxQueue, where each operation is one transaction.  accepted and removed *)
(* are history: every message that an offer put into the queue, and every  *)
(* message that left it, by a take, an eviction or a clear, in order.      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Messages, Strategy, Capacity

ASSUME StrategyType == Strategy \in {"bounded", "unbounded", "dropping", "sliding"}
ASSUME CapacityPositive == Capacity \in Nat \ {0}

VARIABLES items, state, accepted, removed

vars == <<items, state, accepted, removed>>

Init ==
  /\ items = <<>>
  /\ state = "Open"
  /\ accepted = <<>>
  /\ removed = <<>>

HasRoom == Strategy = "unbounded" \/ Len(items) < Capacity

Offer(m) ==
  /\ state = "Open"
  /\ HasRoom
  /\ items' = Append(items, m)
  /\ accepted' = Append(accepted, m)
  /\ UNCHANGED <<state, removed>>

(* A full sliding queue drops its oldest message for the new one. *)
Slide(m) ==
  /\ state = "Open"
  /\ Strategy = "sliding"
  /\ ~HasRoom
  /\ items' = Append(Tail(items), m)
  /\ accepted' = Append(accepted, m)
  /\ removed' = Append(removed, Head(items))
  /\ UNCHANGED state

(* Closing ends with the last message. *)
Take ==
  /\ items # <<>>
  /\ items' = Tail(items)
  /\ removed' = Append(removed, Head(items))
  /\ state' = IF state = "Closing" /\ Tail(items) = <<>> THEN "Done" ELSE state
  /\ UNCHANGED accepted

(* takeAll and clear. *)
TakeAll ==
  /\ items # <<>>
  /\ items' = <<>>
  /\ removed' = removed \o items
  /\ state' = IF state = "Closing" THEN "Done" ELSE state
  /\ UNCHANGED accepted

(* end, interrupt and failCause leave the messages for the takers. *)
End ==
  /\ state = "Open"
  /\ state' = IF items = <<>> THEN "Done" ELSE "Closing"
  /\ UNCHANGED <<items, accepted, removed>>

(* fail and shutdown throw the messages away. *)
Discard ==
  /\ state = "Open"
  /\ state' = "Done"
  /\ items' = <<>>
  /\ removed' = removed \o items
  /\ UNCHANGED accepted

Next == (\E m \in Messages : Offer(m) \/ Slide(m)) \/ Take \/ TakeAll \/ End \/ Discard

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ items \in Seq(Messages)
  /\ state \in {"Open", "Closing", "Done"}
  /\ accepted \in Seq(Messages)
  /\ removed \in Seq(Messages)

(* Messages leave in the order in which they came; none is lost or doubled. *)
InOrder == accepted = removed \o items

Bounded == Strategy # "unbounded" => Len(items) <= Capacity

ClosingHasMessages == state = "Closing" => items # <<>>

DoneIsEmpty == state = "Done" => items = <<>>

Inv == TypeOK /\ InOrder /\ Bounded /\ ClosingHasMessages /\ DoneIsEmpty

(* The queue goes from Open over Closing to Done, and never back. *)
Forward ==
  [][/\ state = "Closing" => state' \in {"Closing", "Done"}
     /\ state = "Done" => state' = "Done"]_vars

(* A queue that isn't open accepts nothing, and one that is done never changes. *)
RefusesOnceClosed == [][state # "Open" => accepted' = accepted]_vars

KeepsDone == [][state # "Done"]_vars

(* Only a sliding queue removes a message to make room. *)
OnlySlidingEvicts == [][Strategy # "sliding" /\ accepted' # accepted => removed' = removed]_vars
=============================================================================
