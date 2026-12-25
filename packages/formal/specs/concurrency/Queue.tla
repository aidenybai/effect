------------------------------- MODULE Queue -------------------------------
(***************************************************************************)
(* effect/Queue as producers and consumers see it.  Messages are numbered  *)
(* in the order they are offered, so "in order" means "lowest first".      *)
(* Every message ever offered is in one of these sets:                     *)
(*                                                                         *)
(*   taken    a consumer has it                                            *)
(*   buffer   the queue accepted it                                        *)
(*   pending  its producer is suspended                                    *)
(*   gone     refused, withdrawn by an interrupted producer, or discarded  *)
(*            by a sliding or dropping queue or by a shutdown              *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Capacity, Unbounded, Strategy, MaxOffered, MaxBatch

ASSUME ConstantTypes ==
  /\ Capacity \in Nat
  /\ Unbounded \in BOOLEAN
  /\ Strategy \in {"suspend", "dropping", "sliding"}
  /\ MaxOffered \in Nat
  /\ MaxBatch \in Nat

VARIABLES offered, taken, buffer, pending, gone, state

vars == <<offered, taken, buffer, pending, gone, state>>

Fits(S) == Unbounded \/ Cardinality(S) <= Capacity

Full(S) == ~Unbounded /\ Cardinality(S) >= Capacity

(* A holds the oldest messages of S. *)
Oldest(A, S) == A \subseteq S /\ \A a \in A, b \in S \ A : a < b

(* A closing queue is done once nothing is left to take. *)
Settled(b, p) == IF state = "Closing" /\ b = {} /\ p = {} THEN "Done" ELSE state

Init ==
  /\ offered = 0
  /\ taken = {}
  /\ buffer = {}
  /\ pending = {}
  /\ gone = {}
  /\ state = "Open"

New(k) == (offered + 1)..(offered + k)

OfferSuspend(k) ==
  /\ Strategy = "suspend"
  /\ \E A \in SUBSET New(k) :
       /\ Oldest(A, New(k))
       /\ buffer' = buffer \cup A
       /\ pending' = pending \cup (New(k) \ A)
       /\ A = New(k) \/ Full(buffer')
       /\ A = {} \/ Fits(buffer')
  /\ UNCHANGED gone

OfferDropping(k) ==
  /\ Strategy = "dropping"
  /\ \E A \in SUBSET New(k) :
       /\ Oldest(A, New(k))
       /\ buffer' = buffer \cup A
       /\ gone' = gone \cup (New(k) \ A)
       /\ A = New(k) \/ Full(buffer')
       /\ A = {} \/ Fits(buffer')
  /\ UNCHANGED pending

(* Discards the oldest messages, and only as many as it must. *)
OfferSliding(k) ==
  /\ Strategy = "sliding"
  /\ \E D \in SUBSET (buffer \cup New(k)) :
       /\ Oldest(D, buffer \cup New(k))
       /\ buffer' = (buffer \cup New(k)) \ D
       /\ gone' = gone \cup D
       /\ Fits(buffer')
       /\ D = {} \/ Full(buffer')
  /\ UNCHANGED pending

Offer(k) ==
  /\ state = "Open"
  /\ offered' = offered + k
  /\ OfferSuspend(k) \/ OfferDropping(k) \/ OfferSliding(k)
  /\ UNCHANGED <<taken, state>>

(* A zero-capacity queue gives the message to a waiting taker at once. *)
HandOver ==
  /\ Capacity = 0 /\ ~Unbounded
  /\ state = "Open"
  /\ buffer = {} /\ pending = {}
  /\ offered' = offered + 1
  /\ taken' = taken \cup {offered + 1}
  /\ UNCHANGED <<buffer, pending, gone, state>>

Refuse(k) ==
  /\ state # "Open"
  /\ offered' = offered + k
  /\ gone' = gone \cup New(k)
  /\ UNCHANGED <<taken, buffer, pending, state>>

(* Takers get the oldest messages, and the freed slots go to the oldest     *)
(* suspended messages in the same step.  S is a batch, or what one wake-up  *)
(* hands to several waiting takers.                                         *)
Take(S) ==
  /\ S # {}
  /\ Oldest(S, buffer \cup pending)
  /\ taken' = taken \cup S
  /\ \E A \in SUBSET (pending \ S) :
       /\ Oldest(A, pending \ S)
       /\ buffer' = (buffer \ S) \cup A
       /\ pending' = (pending \ S) \ A
       /\ Fits(buffer')
       /\ pending' = {} \/ Full(buffer')
  /\ state' = Settled(buffer', pending')
  /\ UNCHANGED <<offered, gone>>

(* An interrupted producer takes back what the queue has not accepted. *)
Withdraw(W) ==
  /\ W # {}
  /\ pending' = pending \ W
  /\ gone' = gone \cup W
  /\ state' = Settled(buffer, pending')
  /\ UNCHANGED <<offered, taken, buffer>>

Close ==
  /\ state = "Open"
  /\ state' = IF buffer = {} /\ pending = {} THEN "Done" ELSE "Closing"
  /\ UNCHANGED <<offered, taken, buffer, pending, gone>>

Shutdown ==
  /\ state # "Done"
  /\ state' = "Done"
  /\ gone' = gone \cup buffer \cup pending
  /\ buffer' = {}
  /\ pending' = {}
  /\ UNCHANGED <<offered, taken>>

Next ==
  \/ \E k \in 1..MaxBatch :
       offered + k <= MaxOffered /\ (Offer(k) \/ Refuse(k))
  \/ offered < MaxOffered /\ HandOver
  \/ \E S \in SUBSET (buffer \cup pending) : Take(S)
  \/ \E W \in SUBSET pending : Withdraw(W)
  \/ Close
  \/ Shutdown

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------

TypeOK ==
  /\ offered \in Nat
  /\ taken \subseteq 1..offered
  /\ buffer \subseteq 1..offered
  /\ pending \subseteq 1..offered
  /\ gone \subseteq 1..offered
  /\ state \in {"Open", "Closing", "Done"}

(* Nothing is lost, and nothing is in two places. *)
Conserved ==
  /\ 1..offered = taken \cup buffer \cup pending \cup gone
  /\ taken \cap buffer = {} /\ taken \cap pending = {} /\ taken \cap gone = {}
  /\ buffer \cap pending = {} /\ buffer \cap gone = {} /\ pending \cap gone = {}

Ordered ==
  /\ \A t \in taken, m \in buffer \cup pending : t < m
  /\ \A b \in buffer, p \in pending : b < p

Bounded == Fits(buffer)

(* No producer waits beside a free slot. *)
NoIdleSlot == pending # {} => Strategy = "suspend" /\ Full(buffer)

DoneIsEmpty == state = "Done" => buffer = {} /\ pending = {}

ClosingHasMessages == state = "Closing" => buffer # {} \/ pending # {}

Inv ==
  /\ TypeOK
  /\ Conserved
  /\ Ordered
  /\ Bounded
  /\ NoIdleSlot
  /\ DoneIsEmpty
  /\ ClosingHasMessages

(* Every message goes to its consumer after all the messages taken before. *)
DeliversInOrder == [][\A t \in taken, m \in taken' \ taken : t < m]_vars

TakenForGood == [][taken \subseteq taken' /\ gone \subseteq gone']_vars

(* While the queue is open, only an interrupted producer and a sliding or   *)
(* dropping queue give up messages.                                         *)
NothingDiscarded ==
  [][Strategy = "suspend" /\ state' # "Done" => gone' \cap (taken \cup buffer) = {}]_vars
=============================================================================
