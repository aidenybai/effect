------------------------- MODULE PubSubReplayProofs -------------------------
(* PubSubReplay.tla for any capacity, replay size and set of subscribers. *)
EXTENDS PubSubReplay, TLAPS

LEMMA SlotsOf == \A s \in Subscribers : live[s] \subseteq Slots
  BY DEF Slots

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY ConstantTypes
  DEF Init, Inv, TypeOK, Complete, Ordered, NoGap, ReplayBounded, InactiveIsEmpty, Nothing, Messages
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE ConstantTypes DEF Inv, Messages
  <2>1. ASSUME NEW s \in Subscribers, Subscribe(s) PROVE Inv'
    <3>1. TypeOK'
      BY <2>1 DEF TypeOK, Subscribe
    <3>2. Complete'
      BY <2>1 DEF TypeOK, Subscribe, Complete, InactiveIsEmpty
    <3>3. ASSUME NEW t \in active' PROVE t \in Subscribers /\ (t # s => t \in active)
      BY <2>1 DEF TypeOK, Subscribe
    <3>4. /\ replay'[s] = {m \in 1..accepted : m > accepted - Replay} /\ live'[s] = {}
          /\ received'[s] = {} /\ missed'[s] = {}
          /\ \A t \in Subscribers \ {s} : /\ replay'[t] = replay[t] /\ live'[t] = live[t]
                                         /\ received'[t] = received[t] /\ missed'[t] = missed[t]
      BY <2>1 DEF TypeOK, Subscribe, InactiveIsEmpty
    <3>5. Ordered'
      BY <3>3, <3>4 DEF Ordered
    <3>6. NoGap' /\ ReplayBounded'
      BY <2>1, <3>3, <3>4 DEF NoGap, ReplayBounded, Subscribe, TypeOK
    <3>7. InactiveIsEmpty'
      BY <2>1, <3>4 DEF InactiveIsEmpty, Subscribe
    <3> QED BY <3>1, <3>2, <3>5, <3>6, <3>7
  <2>2. ASSUME NEW s \in Subscribers, Unsubscribe(s) PROVE Inv'
    BY <2>2 DEF TypeOK, Unsubscribe, Complete, Ordered, NoGap, ReplayBounded, InactiveIsEmpty
  <2>3. ASSUME NEW s \in Subscribers, NEW c \in 1..accepted, Take(s, c) PROVE Inv'
    <3>1. TypeOK'
      BY <2>3 DEF TypeOK, Take
    <3>2. Complete'
      BY <2>3 DEF TypeOK, Take, Complete
    <3>3. Ordered'
      BY <2>3 DEF TypeOK, Take, Ordered
    <3>4. NoGap' /\ ReplayBounded' /\ InactiveIsEmpty'
      BY <2>3 DEF TypeOK, Take, NoGap, ReplayBounded, InactiveIsEmpty
    <3> QED BY <3>1, <3>2, <3>3, <3>4
  <2>4. CASE Accept
    <3>1. TypeOK'
      BY <2>4 DEF TypeOK, Accept
    <3>2. Complete'
      BY <2>4 DEF TypeOK, Accept, Complete
    <3>3. Ordered'
      BY <2>4 DEF TypeOK, Accept, Ordered
    <3>4. NoGap'
      BY <2>4 DEF TypeOK, Accept, NoGap
    <3>5. ReplayBounded' /\ InactiveIsEmpty'
      BY <2>4 DEF TypeOK, Accept, ReplayBounded, InactiveIsEmpty
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5
  <2>5. ASSUME NEW m \in Slots, Slide(m) PROVE Inv'
    <3> USE <2>5 DEF Slide
    <3>1. m \in 1..accepted /\ \A s \in Subscribers : \A x \in live[s] : m <= x
      BY SlotsOf DEF Lowest, Slots, TypeOK
    <3>2. TypeOK'
      BY <3>1 DEF TypeOK, Lowest
    <3>3. ASSUME NEW s \in active, Keeps(s, m)
          PROVE  /\ m \in live[s] /\ m \notin replay[s]
                 /\ replay'[s] = (replay[s] \cup {m}) \ Lowest(replay[s])
                 /\ live'[s] = (live[s] \ {m}) \cup {accepted + 1}
                 /\ missed'[s] = missed[s] \cup Lowest(replay[s])
                 /\ Lowest(replay[s]) \subseteq replay[s]
      <4>1. s \in Subscribers /\ m \notin replay[s]
        BY <3>3 DEF Keeps, TypeOK
      <4>2. PICK w \in replay[s] : w < m
        BY <3>3 DEF Keeps
      <4>3. m \in live[s]
        BY <3>1, <4>1, <4>2 DEF NoGap
      <4> QED BY <3>3, <4>1, <4>3 DEF Lowest
    <3>4. ASSUME NEW s \in active, ~Keeps(s, m)
          PROVE  /\ replay'[s] = replay[s]
                 /\ live'[s] = (live[s] \ {m}) \cup {accepted + 1}
                 /\ missed'[s] = missed[s] \cup (live[s] \cap {m})
                 /\ m \in live[s] => replay[s] = {}
      BY <3>1, <3>4 DEF Keeps, TypeOK, Ordered
    <3>a. /\ TypeOK /\ Complete /\ Ordered /\ NoGap /\ ReplayBounded /\ InactiveIsEmpty
          /\ accepted' = accepted + 1 /\ UNCHANGED <<active, start, received>>
          /\ Sliding /\ accepted \in Nat
      BY DEF TypeOK
    <3>b. InactiveIsEmpty'
      BY DEF InactiveIsEmpty, Keeps
    <3> USE <3>a
    <3> HIDE <2>5 DEF Slide, Inv
    <3>5. Complete'
      <4> SUFFICES ASSUME NEW s \in active
                   PROVE  /\ (received[s] \cup replay'[s] \cup live'[s] \cup missed'[s]) = {x \in 1..(accepted + 1) : x > start[s]}
                          /\ received[s] \cap (replay'[s] \cup live'[s] \cup missed'[s]) = {}
                          /\ missed'[s] \cap (replay'[s] \cup live'[s]) = {}
                          /\ replay'[s] \cap live'[s] = {}
                          /\ missed'[s] # {} => Sliding
        BY DEF Complete
      <4>1. start[s] <= accepted
        BY <3>1, SlotsOf DEF Complete, TypeOK, Slots
      <4>2. CASE Keeps(s, m)
        BY <3>3, <4>1, <4>2 DEF Complete, TypeOK
      <4>3. CASE ~Keeps(s, m)
        BY <3>4, <4>1, <4>3 DEF Complete, TypeOK
      <4> QED BY <4>2, <4>3
    <3>6. Ordered'
      <4> SUFFICES ASSUME NEW s \in active
                   PROVE  /\ \A x \in replay'[s] \cup live'[s], r \in received[s] \cup missed'[s] : r < x
                          /\ \A w \in replay'[s], x \in live'[s] : w < x
        BY DEF Ordered
      <4>1. s \in Subscribers
        BY DEF TypeOK
      <4>2. CASE Keeps(s, m)
        <5>1. replay[s] \subseteq 1..accepted /\ live[s] \subseteq 1..accepted
          BY <4>1 DEF TypeOK
        <5>2. received[s] \subseteq 1..accepted /\ missed[s] \subseteq 1..accepted
          BY <4>1 DEF TypeOK
        <5>3. \A x \in replay'[s] \cup live'[s], r \in received[s] \cup missed[s] : r < x
          BY <3>1, <3>3, <4>2, <5>1, <5>2 DEF Ordered
        <5>4. \A x \in replay'[s] \cup live'[s], r \in Lowest(replay[s]) : r < x
          BY <3>1, <3>3, <4>2, <5>1 DEF Ordered, Lowest
        <5>5. \A w \in replay'[s], x \in live'[s] : w < x
          BY <3>1, <3>3, <4>1, <4>2, <5>1 DEF Ordered
        <5> QED BY <3>3, <4>2, <5>3, <5>4, <5>5
      <4>3. CASE ~Keeps(s, m)
        <5>1. replay[s] \subseteq 1..accepted /\ live[s] \subseteq 1..accepted
          BY <4>1 DEF TypeOK
        <5>2. received[s] \subseteq 1..accepted /\ missed[s] \subseteq 1..accepted
          BY <4>1 DEF TypeOK
        <5>3. \A x \in replay[s] \cup live'[s], r \in received[s] \cup missed[s] : r < x
          BY <3>1, <3>4, <4>3, <5>1, <5>2 DEF Ordered
        <5>4. \A x \in replay[s] \cup live'[s] : m \in live[s] => m < x
          BY <3>1, <3>4, <4>1, <4>3, <5>1
        <5>5. \A w \in replay[s], x \in live'[s] : w < x
          BY <3>1, <3>4, <4>3, <5>1 DEF Ordered
        <5> QED BY <3>4, <4>3, <5>3, <5>4, <5>5
      <4> QED BY <4>2, <4>3
    <3>7. NoGap'
      <4> SUFFICES ASSUME NEW s \in active, NEW w \in replay'[s] \cup live'[s],
                          NEW x \in 1..(accepted + 1), x > w
                   PROVE  x \in replay'[s] \cup live'[s]
        BY DEF NoGap
      <4>1. s \in Subscribers
        BY DEF TypeOK
      <4>2. CASE x = accepted + 1
        BY <3>3, <3>4, <4>2
      <4>3. CASE x # accepted + 1 /\ Keeps(s, m)
        <5>1. w \in replay[s] \cup live[s] /\ x \in 1..accepted
          BY <3>3, <4>1, <4>3 DEF TypeOK
        <5>2. x \in replay[s] \cup live[s]
          BY <5>1 DEF NoGap
        <5>3. x \notin Lowest(replay[s])
          <6> SUFFICES ASSUME x \in Lowest(replay[s]) PROVE FALSE
            OBVIOUS
          <6>1. x \in replay[s] /\ \A y \in replay[s] : x <= y
            BY DEF Lowest
          <6>2. w \in 1..accepted
            BY <4>1, <5>1 DEF TypeOK
          <6>3. x <= w
            BY <5>1, <6>1, <6>2 DEF Ordered
          <6> QED BY <5>1, <6>2, <6>3
        <5> QED BY <3>3, <4>3, <5>2, <5>3
      <4>4. CASE x # accepted + 1 /\ ~Keeps(s, m)
        <5>1. w \in replay[s] \cup live[s] /\ x \in 1..accepted
          BY <3>4, <4>1, <4>4 DEF TypeOK
        <5>2. x \in replay[s] \cup live[s]
          BY <5>1 DEF NoGap
        <5>3. x \in live[s] => x # m
          BY <3>1, <3>4, <4>1, <4>4, <5>1 DEF TypeOK
        <5> QED BY <3>4, <4>4, <5>2, <5>3
      <4> QED BY <4>2, <4>3, <4>4
    <3>8. ReplayBounded'
      <4> SUFFICES ASSUME NEW s \in active, NEW a \in replay'[s], NEW b \in replay'[s]
                   PROVE  b - a < Replay
        BY DEF ReplayBounded
      <4>1. CASE ~Keeps(s, m)
        BY <3>4, <4>1 DEF ReplayBounded, TypeOK
      <4>2. CASE Keeps(s, m)
        <5>1. m - 1 \in replay[s]
          BY <3>1, <3>3, <4>2 DEF Keeps, NoGap, TypeOK
        <5>2. a \in 1..accepted /\ b \in 1..accepted /\ b <= m
          BY <3>1, <3>3, <4>2 DEF Keeps, TypeOK
        <5>3. a = m \/ (a \in replay[s] /\ \E x \in replay[s] : x < a)
          BY <3>3, <4>2 DEF Lowest, TypeOK
        <5>4. CASE a = m
          BY <3>1, <5>2, <5>4, ConstantTypes
        <5>5. CASE a # m
          <6>1. PICK x \in replay[s] : x < a
            BY <5>3, <5>5
          <6>2. (m - 1) - x < Replay /\ x \in 1..accepted
            BY <5>1, <6>1 DEF ReplayBounded, TypeOK
          <6> QED BY <3>1, <5>2, <6>1, <6>2, ConstantTypes
        <5> QED BY <5>4, <5>5
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>2, <3>5, <3>6, <3>7, <3>8, <3>b DEF Inv
  <2>6. CASE UNCHANGED vars
    BY <2>6 DEF vars, TypeOK, Complete, Ordered, NoGap, ReplayBounded, InactiveIsEmpty
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

(* A subscriber that joins gets the last messages first, then every newer one. *)
THEOREM ReplaysTheLast ==
  ASSUME NEW s \in Subscribers, Inv, Subscribe(s)
  PROVE  replay'[s] = {m \in 1..accepted : m > accepted - Replay} /\ live'[s] = {}
  BY DEF Subscribe, Inv, TypeOK, InactiveIsEmpty
=============================================================================
