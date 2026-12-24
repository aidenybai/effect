------------------------------- MODULE PubSub -------------------------------
(***************************************************************************)
(* effect/PubSub as publishers and subscribers see it, without replay.     *)
(* Messages are numbered in the order they are published.                  *)
(*                                                                         *)
(*   accepted     messages the PubSub took from their publishers           *)
(*   pending      messages of suspended publishers                         *)
(*   gone         refused, or withdrawn by an interrupted publisher        *)
(*   active       current subscribers                                      *)
(*   before[s]    what was accepted before s subscribed                    *)
(*   inbox[s]     accepted messages that s can still take                  *)
(*   received[s]  what s took                                              *)
(*   missed[s]    what a sliding PubSub discarded before s took it         *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Subscribers, Capacity, Unbounded, Strategy, MaxPublished, MaxBatch

ASSUME ConstantTypes ==
  /\ Capacity \in Nat \ {0}
  /\ Unbounded \in BOOLEAN
  /\ Strategy \in {"suspend", "dropping", "sliding"}
  /\ MaxPublished \in Nat
  /\ MaxBatch \in Nat

VARIABLES published, accepted, pending, gone, active, before, inbox, received, missed, state

vars == <<published, accepted, pending, gone, active, before, inbox, received, missed, state>>

Upto(S, n) == {m \in S : m <= n}

(* A message takes up a slot until every subscriber has it. *)
Slots(i) == UNION {i[s] : s \in Subscribers}

Fits(S) == Unbounded \/ Cardinality(S) <= Capacity

Full(S) == ~Unbounded /\ Cardinality(S) >= Capacity

New(k) == (published + 1)..(published + k)

Nothing == [s \in Subscribers |-> {}]

Init ==
  /\ published = 0
  /\ accepted = {} /\ pending = {} /\ gone = {}
  /\ active \in SUBSET Subscribers
  /\ before = Nothing /\ inbox = Nothing /\ received = Nothing /\ missed = Nothing
  /\ state = "Open"

Subscribe(s) ==
  /\ state # "Down"
  /\ s \notin active
  /\ active' = active \cup {s}
  /\ before' = [before EXCEPT ![s] = accepted]
  /\ received' = [received EXCEPT ![s] = {}]
  /\ missed' = [missed EXCEPT ![s] = {}]
  /\ UNCHANGED <<published, accepted, pending, gone, inbox, state>>

(* Accepts messages up to a, discards up to c, and gives each s up to r[s]. *)
Deal(k, L, a, c, late, r) ==
  LET waiting == pending \cup New(k)
      A == Upto(waiting, a)
      rest == waiting \ A
      all(s) == IF s \in active \ L THEN inbox[s] \cup A ELSE {}
      (* What s receives is a prefix, or a prefix of what isn't discarded. *)
      R(s) == {m \in all(s) : m <= r[s] /\ (late => m > c)}
      M(s) == Upto(all(s), c) \ R(s)
  IN
  /\ Strategy # "sliding" => c = 0 /\ ~late
  /\ accepted' = accepted \cup A
  /\ received' = [s \in Subscribers |-> received[s] \cup R(s)]
  /\ missed' = [s \in Subscribers |-> missed[s] \cup M(s)]
  /\ inbox' = [s \in Subscribers |-> all(s) \ (R(s) \cup M(s))]
  /\ Fits(Slots(inbox'))
  /\ (\A s \in Subscribers : M(s) = {}) \/ Full(Slots(inbox'))
  /\ rest = {} \/ (Full(Slots(inbox')) /\ Strategy # "sliding")
  /\ IF Strategy = "suspend"
     THEN pending' = rest /\ gone' = gone
     ELSE pending' = {} /\ gone' = gone \cup rest

(***************************************************************************)
(* Publishes k messages, lets the subscribers in L leave, and hands out    *)
(* messages, all in one step: a publish serves the subscribers that wait,  *)
(* and a take or a leaving subscriber makes room for suspended publishers. *)
(***************************************************************************)
Flow(k, L) ==
  /\ state = "Open" \/ (state = "Ended" /\ k = 0)
  /\ published' = published + k
  /\ active' = active \ L
  /\ \E a, c \in 0..(published + k), late \in BOOLEAN, r \in [Subscribers -> 0..(published + k)] :
       Deal(k, L, a, c, late, r)
  /\ UNCHANGED <<before, state>>

(* An interrupted publisher takes back what was not accepted. *)
Withdraw(W) ==
  /\ pending' = pending \ W
  /\ gone' = gone \cup W
  /\ UNCHANGED <<published, accepted, active, before, inbox, received, missed, state>>

Refuse(k) ==
  /\ state # "Open"
  /\ published' = published + k
  /\ gone' = gone \cup New(k)
  /\ UNCHANGED <<accepted, pending, active, before, inbox, received, missed, state>>

(* Subscribers can still take their inbox, then the final message. *)
End ==
  /\ state = "Open"
  /\ state' = "Ended"
  /\ gone' = gone \cup pending
  /\ pending' = {}
  /\ UNCHANGED <<published, accepted, active, before, inbox, received, missed>>

Shutdown ==
  /\ state' = "Down"
  /\ gone' = gone \cup pending
  /\ pending' = {}
  /\ active' = {}
  /\ inbox' = Nothing
  /\ UNCHANGED <<published, accepted, before, received, missed>>

Next ==
  \/ \E s \in Subscribers : Subscribe(s)
  \/ \E k \in 0..MaxBatch, L \in SUBSET active :
       published + k <= MaxPublished /\ (Flow(k, L) \/ Refuse(k))
  \/ \E W \in SUBSET pending : Withdraw(W)
  \/ End
  \/ Shutdown

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------

Messages == 1..published

TypeOK ==
  /\ published \in Nat
  /\ accepted \subseteq Messages /\ pending \subseteq Messages /\ gone \subseteq Messages
  /\ active \subseteq Subscribers
  /\ before \in [Subscribers -> SUBSET Messages]
  /\ inbox \in [Subscribers -> SUBSET Messages]
  /\ received \in [Subscribers -> SUBSET Messages]
  /\ missed \in [Subscribers -> SUBSET Messages]
  /\ state \in {"Open", "Ended", "Down"}

(* Every message is accepted, waits, or went back to its publisher. *)
Conserved ==
  /\ Messages = accepted \cup pending \cup gone
  /\ accepted \cap pending = {} /\ accepted \cap gone = {} /\ pending \cap gone = {}

(* A subscriber has received, can still take, or missed exactly the        *)
(* messages that were accepted since it subscribed.                        *)
Complete ==
  \A s \in active :
    /\ before[s] \subseteq accepted
    /\ accepted \ before[s] = received[s] \cup inbox[s] \cup missed[s]
    /\ received[s] \cap inbox[s] = {} /\ received[s] \cap missed[s] = {} /\ inbox[s] \cap missed[s] = {}
    /\ received[s] \cap before[s] = {} /\ inbox[s] \cap before[s] = {}
    /\ missed[s] # {} => Strategy = "sliding"

Ordered ==
  /\ \A a \in accepted, p \in pending : a < p
  /\ \A s \in active : \A m \in inbox[s] :
       /\ \A r \in received[s] \cup missed[s] : r < m
       /\ \A b \in before[s] : b < m

Bounded == Fits(Slots(inbox))

(* No publisher waits beside a free slot. *)
NoIdleSlot == pending # {} => Full(Slots(inbox)) /\ Strategy = "suspend" /\ state = "Open"

InactiveIsEmpty == \A s \in Subscribers \ active : inbox[s] = {}

Inv ==
  /\ TypeOK
  /\ Conserved
  /\ Complete
  /\ Ordered
  /\ Bounded
  /\ NoIdleSlot
  /\ InactiveIsEmpty

(* Each subscriber gets its messages in the order they were published. *)
DeliversInOrder ==
  [][\A s \in active \cap active' : \A r \in received[s], m \in received'[s] \ received[s] : r < m]_vars
=============================================================================
