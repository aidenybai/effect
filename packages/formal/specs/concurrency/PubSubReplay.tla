---------------------------- MODULE PubSubReplay ----------------------------
(***************************************************************************)
(* The replay buffer of effect/PubSub, with a sliding or dropping PubSub.  *)
(* Messages are numbered in the order they are accepted.                   *)
(*                                                                         *)
(*   accepted     how many messages were accepted                          *)
(*   active       current subscribers                                      *)
(*   start[s]     s can receive the messages after this one                *)
(*   replay[s]    older messages that s can take before its live ones      *)
(*   live[s]      messages for s that take up slots of the PubSub          *)
(*   received[s]  what s took                                              *)
(*   missed[s]    what was discarded before s took it                      *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Subscribers, Capacity, Replay, Sliding, MaxAccepted

ASSUME ConstantTypes ==
  /\ Capacity \in Nat \ {0}
  /\ Replay \in Nat \ {0}
  /\ Sliding \in BOOLEAN
  /\ MaxAccepted \in Nat

VARIABLES accepted, active, start, replay, live, received, missed

vars == <<accepted, active, start, replay, live, received, missed>>

Slots == UNION {live[s] : s \in Subscribers}

IsFull == Cardinality(Slots) >= Capacity

Nothing == [s \in Subscribers |-> {}]

Lowest(S) == {m \in S : \A x \in S : m <= x}

Init ==
  /\ accepted = 0
  /\ active \in SUBSET Subscribers
  /\ start = [s \in Subscribers |-> 0]
  /\ replay = Nothing /\ live = Nothing /\ received = Nothing /\ missed = Nothing

(* A new subscriber first gets the last messages again. *)
Subscribe(s) ==
  /\ s \notin active
  /\ active' = active \cup {s}
  /\ replay' = [replay EXCEPT ![s] = {m \in 1..accepted : m > accepted - Replay}]
  /\ start' = [start EXCEPT ![s] = IF accepted > Replay THEN accepted - Replay ELSE 0]
  /\ received' = [received EXCEPT ![s] = {}]
  /\ missed' = [missed EXCEPT ![s] = {}]
  /\ UNCHANGED <<accepted, live>>

Unsubscribe(s) ==
  /\ s \in active
  /\ active' = active \ {s}
  /\ replay' = [replay EXCEPT ![s] = {}]
  /\ live' = [live EXCEPT ![s] = {}]
  /\ UNCHANGED <<accepted, start, received, missed>>

Accept ==
  /\ ~IsFull
  /\ accepted' = accepted + 1
  /\ live' = [s \in Subscribers |-> IF s \in active THEN live[s] \cup {accepted + 1} ELSE {}]
  /\ UNCHANGED <<active, start, replay, received, missed>>

(***************************************************************************)
(* A full sliding PubSub evicts its oldest message m. A subscriber that    *)
(* still has messages to replay keeps m and gives up its oldest message    *)
(* instead, so that it doesn't see a gap.                                  *)
(***************************************************************************)
Keeps(s, m) == replay[s] # {} /\ \A w \in replay[s] : w < m

Slide(m) ==
  /\ Sliding /\ IsFull
  /\ m \in Lowest(Slots)
  /\ accepted' = accepted + 1
  /\ replay' = [s \in Subscribers |->
       IF Keeps(s, m) THEN (replay[s] \cup {m}) \ Lowest(replay[s]) ELSE replay[s]]
  /\ live' = [s \in Subscribers |->
       IF s \in active THEN (live[s] \ {m}) \cup {accepted + 1} ELSE {}]
  /\ missed' = [s \in Subscribers |->
       missed[s] \cup (IF Keeps(s, m) THEN Lowest(replay[s]) ELSE live[s] \cap {m})]
  /\ UNCHANGED <<active, start, received>>

(* Takes the messages up to c. *)
Take(s, c) ==
  /\ s \in active
  /\ received' = [received EXCEPT ![s] = @ \cup {m \in replay[s] \cup live[s] : m <= c}]
  /\ replay' = [replay EXCEPT ![s] = {m \in @ : m > c}]
  /\ live' = [live EXCEPT ![s] = {m \in @ : m > c}]
  /\ UNCHANGED <<accepted, active, start, missed>>

Next ==
  \/ \E s \in Subscribers :
       Subscribe(s) \/ Unsubscribe(s) \/ \E c \in 1..accepted : Take(s, c)
  \/ accepted < MaxAccepted /\ (Accept \/ \E m \in Slots : Slide(m))

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------

Messages == 1..accepted

TypeOK ==
  /\ accepted \in Nat
  /\ active \subseteq Subscribers
  /\ start \in [Subscribers -> 0..accepted]
  /\ replay \in [Subscribers -> SUBSET Messages]
  /\ live \in [Subscribers -> SUBSET Messages]
  /\ received \in [Subscribers -> SUBSET Messages]
  /\ missed \in [Subscribers -> SUBSET Messages]

(* A subscriber received, can still take, or missed exactly the messages   *)
(* since it subscribed and the replayed ones, each once.                   *)
Complete ==
  \A s \in active :
    /\ received[s] \cup replay[s] \cup live[s] \cup missed[s] = {m \in Messages : m > start[s]}
    /\ received[s] \cap (replay[s] \cup live[s] \cup missed[s]) = {}
    /\ missed[s] \cap (replay[s] \cup live[s]) = {}
    /\ replay[s] \cap live[s] = {}
    /\ missed[s] # {} => Sliding

Ordered ==
  \A s \in active :
    /\ \A m \in replay[s] \cup live[s], r \in received[s] \cup missed[s] : r < m
    /\ \A w \in replay[s], m \in live[s] : w < m

(* What a subscriber can take has no gap, up to the newest message. *)
NoGap == \A s \in active : \A w \in replay[s] \cup live[s] : \A m \in Messages :
           m > w => m \in replay[s] \cup live[s]

(* It never replays more than was asked for. *)
ReplayBounded == \A s \in active : \A a, b \in replay[s] : b - a < Replay

InactiveIsEmpty == \A s \in Subscribers \ active : replay[s] = {} /\ live[s] = {}

Bounded == Cardinality(Slots) <= Capacity

Inv ==
  /\ TypeOK
  /\ Complete
  /\ Ordered
  /\ NoGap
  /\ ReplayBounded
  /\ InactiveIsEmpty
=============================================================================
