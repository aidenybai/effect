------------------------ MODULE SubscriptionRefProofs ------------------------
(* SubscriptionRef.tla for any number of subscribers and values. *)
EXTENDS SubscriptionRef, NaturalsInduction, TLAPS

LEMMA Step == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1> USE ConstantTypes DEF Inv, TypeOK, NoGap
<1>1. ASSUME NEW S \in SUBSET subscribers, Change(S) PROVE Inv'
  BY <1>1 DEF Change
<1>2. ASSUME NEW s \in Subscribers, Subscribe(s) PROVE Inv'
  BY <1>2 DEF Subscribe
<1>3. ASSUME NEW s \in Subscribers, Receive(s) PROVE Inv'
  BY <1>3 DEF Receive
<1>4. ASSUME NEW s \in Subscribers, Leave(s) PROVE Inv'
  BY <1>4 DEF Leave
<1>5. CASE UNCHANGED vars
  BY <1>5 DEF vars
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Next

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, NoGap
<1> QED BY <1>1, Step, PTL DEF Spec

THEOREM Safety == Spec => InOrder
<1>1. Inv /\ [Next]_vars =>
        [\A s \in Subscribers : \A new \in seen'[s] \ seen[s], old \in seen[s] : old < new]_vars
  BY DEF Inv, TypeOK, NoGap, Next, Change, Subscribe, Receive, Leave, vars
<1> QED BY <1>1, Inductive, PTL DEF Spec, InOrder

Near(s, v, n) == n \in Nat /\ Behind(s, v) /\ v - next[s] < n

Done(s, v) == v \in seen[s] \/ s \notin subscribers

(* While s stays, the distance to v shrinks. *)
LEMMA Approaches ==
  ASSUME NEW s, NEW v, NEW n
  PROVE Spec /\ WF_vars(Receive(s)) => (Near(s, v, n) ~> (Near(s, v, n - 1) \/ Done(s, v)))
<1>1. Inv /\ Near(s, v, n) /\ [Next]_vars => Near(s, v, n)' \/ Near(s, v, n - 1)' \/ Done(s, v)'
  <2> SUFFICES ASSUME Inv, Near(s, v, n), [Next]_vars PROVE Near(s, v, n)' \/ Done(s, v)'
    OBVIOUS
  <2> USE DEF Inv, TypeOK, NoGap, Behind, Near, Done
  <2>1. ASSUME NEW S \in SUBSET subscribers, Change(S) PROVE Near(s, v, n)' \/ Done(s, v)'
    BY <2>1 DEF Change
  <2>2. ASSUME NEW t \in Subscribers, Subscribe(t) PROVE Near(s, v, n)' \/ Done(s, v)'
    BY <2>2 DEF Subscribe
  <2>3. ASSUME NEW t \in Subscribers, Receive(t) PROVE Near(s, v, n)' \/ Done(s, v)'
    BY <2>3 DEF Receive
  <2>4. ASSUME NEW t \in Subscribers, Leave(t) PROVE Near(s, v, n)' \/ Done(s, v)'
    BY <2>4 DEF Leave
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1>2. Inv /\ Near(s, v, n) /\ <<Receive(s)>>_vars => Near(s, v, n - 1)' \/ Done(s, v)'
  BY DEF Inv, TypeOK, Behind, Near, Done, Receive
<1>3. Inv /\ Near(s, v, n) => ENABLED <<Receive(s)>>_vars
  <2> SUFFICES ASSUME Inv, Near(s, v, n) PROVE ENABLED <<Receive(s)>>_vars
    OBVIOUS
  <2>1. s \in Subscribers /\ s \in subscribers /\ next[s] \in Nat /\ current \in next[s] .. current
    BY DEF Inv, TypeOK, Behind, Near
  <2>2. [next EXCEPT ![s] = current + 1] # next
    BY <2>1 DEF Inv, TypeOK
  <2> QED BY <2>1, <2>2, ExpandENABLED DEF Receive, vars
<1> QED BY <1>1, <1>2, <1>3, Inductive, PTL DEF Spec

Arrives(s, v, n) == Spec /\ WF_vars(Receive(s)) => (Near(s, v, n) ~> Done(s, v))

LEMMA Base == ASSUME NEW s, NEW v PROVE Arrives(s, v, 0)
<1>1. Inv => ~Near(s, v, 0)
  BY DEF Inv, TypeOK, Near, Behind
<1> QED BY <1>1, Inductive, PTL DEF Arrives

LEMMA Climb == ASSUME NEW s, NEW v, NEW n PROVE Arrives(s, v, n - 1) => Arrives(s, v, n)
BY Approaches, PTL DEF Arrives

LEMMA CatchesUp == ASSUME NEW s, NEW v PROVE \A n \in Nat : Arrives(s, v, n)
<1> DEFINE P(n) == Arrives(s, v, n)
<1>1. P(0)
  BY Base
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n + 1)
  <2>1. (n + 1) - 1 = n
    OBVIOUS
  <2>2. P((n + 1) - 1) => P(n + 1)
    BY Climb
  <2> QED BY <1>2, <2>1, <2>2
<1> HIDE DEF P
<1>3. \A n \in Nat : P(n)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF P

Reaches(s, v) == Spec /\ WF_vars(Receive(s)) => (Behind(s, v) ~> Done(s, v))

LEMMA Follows ==
  ASSUME NEW s, NEW v
  PROVE Arrives(s, v, v + 1) => Reaches(s, v)
<1>1. Inv /\ Behind(s, v) => Near(s, v, v + 1)
  BY DEF Inv, TypeOK, Near, Behind
<1> QED BY <1>1, Inductive, PTL DEF Arrives, Reaches

THEOREM Liveness == FairSpec => Delivers
<1>1. ASSUME NEW s \in Subscribers, NEW v \in 0 .. MaxValue
      PROVE FairSpec => (Behind(s, v) ~> Done(s, v))
  <2>1. v + 1 \in Nat
    OBVIOUS
  <2>2. Arrives(s, v, v + 1)
    BY <2>1, CatchesUp
  <2>3. Reaches(s, v)
    BY <2>2, Follows
  <2> QED BY <2>3 DEF FairSpec, Reaches
<1> QED BY <1>1 DEF Delivers, Done
=============================================================================
