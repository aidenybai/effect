--------------------------- MODULE SubscriptionRef ---------------------------
(***************************************************************************)
(* effect/SubscriptionRef. The values are numbered in the order in which   *)
(* the ref held them, so "in order" means lowest first.                    *)
(*                                                                         *)
(*   current   the value that the ref holds                                *)
(*   from[s]   the value that the ref held when s subscribed               *)
(*   next[s]   the value that s gets next                                  *)
(*   seen[s]   the values that s got                                       *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Subscribers, MaxValue

ASSUME ConstantTypes == MaxValue \in Nat

VARIABLES current, subscribers, from, next, seen

vars == <<current, subscribers, from, next, seen>>

Init ==
  /\ current = 0
  /\ subscribers = {}
  /\ from = [s \in Subscribers |-> 0]
  /\ next = [s \in Subscribers |-> 0]
  /\ seen = [s \in Subscribers |-> {}]

(* One change, which the subscribers in S get at once because they had caught *)
(* up. An update that fails or changes nothing is a stutter.                 *)
Change(S) ==
  /\ current < MaxValue
  /\ \A s \in S : next[s] = current + 1
  /\ current' = current + 1
  /\ next' = [s \in Subscribers |-> IF s \in S THEN current + 2 ELSE next[s]]
  /\ seen' = [s \in Subscribers |-> IF s \in S THEN seen[s] \cup {current + 1} ELSE seen[s]]
  /\ UNCHANGED <<subscribers, from>>

(* A new subscriber gets the current value at once. *)
Subscribe(s) ==
  /\ s \in Subscribers \ subscribers
  /\ seen[s] = {}
  /\ subscribers' = subscribers \cup {s}
  /\ from' = [from EXCEPT ![s] = current]
  /\ next' = [next EXCEPT ![s] = current + 1]
  /\ seen' = [seen EXCEPT ![s] = {current}]
  /\ UNCHANGED current

(* A subscriber gets one or more of the values that it hasn't seen. *)
Receive(s) == \E v \in next[s] .. current :
  /\ s \in subscribers
  /\ seen' = [seen EXCEPT ![s] = @ \cup (next[s] .. v)]
  /\ next' = [next EXCEPT ![s] = v + 1]
  /\ UNCHANGED <<current, subscribers, from>>

Leave(s) ==
  /\ s \in subscribers
  /\ subscribers' = subscribers \ {s}
  /\ UNCHANGED <<current, from, next, seen>>

Next ==
  \/ \E S \in SUBSET subscribers : Change(S)
  \/ \E s \in Subscribers : Subscribe(s) \/ Receive(s) \/ Leave(s)

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ \A s \in Subscribers : WF_vars(Receive(s))

-----------------------------------------------------------------------------

TypeOK ==
  /\ current \in Nat
  /\ subscribers \subseteq Subscribers
  /\ from \in [Subscribers -> Nat]
  /\ next \in [Subscribers -> Nat]
  /\ seen \in [Subscribers -> SUBSET Nat]

(* A subscriber got the value at the moment it came and each one after that. *)
NoGap ==
  \A s \in Subscribers :
    \/ seen[s] = {} /\ s \notin subscribers
    \/ seen[s] = from[s] .. next[s] - 1 /\ from[s] < next[s] /\ next[s] <= current + 1

Inv == TypeOK /\ NoGap

(* What a subscriber gets is newer than everything it got before. *)
InOrder ==
  [][\A s \in Subscribers : \A new \in seen'[s] \ seen[s], old \in seen[s] : old < new]_vars

Behind(s, v) == s \in subscribers /\ v \in next[s] .. current

(* A subscriber that stays gets every value. *)
Delivers ==
  \A s \in Subscribers, v \in 0 .. MaxValue : Behind(s, v) ~> (v \in seen[s] \/ s \notin subscribers)
=============================================================================
