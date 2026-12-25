-------------------------- MODULE AtomRefListProofs --------------------------
EXTENDS AtomRefList, TLAPS, NaturalsInduction

(* The links lead to all listeners and to nobody else. *)
LEMMA WalkMeetsActive ==
  ASSUME TypeOK, Linked
  PROVE  Walk = active
<1>1. ASSUME NEW l \in Walk PROVE l \in active
  <2>1. active \cup {0} \in SUBSET (0..count)
    BY DEF TypeOK
  <2>2. IsClosed(active \cup {0})
    BY DEF IsClosed, Linked, IsNext
  <2>3. l \in active \cup {0} /\ l \in 1..count
    BY <2>1, <2>2, <1>1 DEF Walk
  <2> QED BY <2>3
<1>2. ASSUME NEW l \in active PROVE l \in Walk
  <2>1. SUFFICES ASSUME NEW S \in SUBSET (0..count), IsClosed(S) PROVE l \in S
    BY <1>2 DEF Walk, TypeOK
  <2> DEFINE P(n) == count - n \in active => count - n \in S
  <2>2. \A n \in Nat: (\A m \in 0..(n - 1): P(m)) => P(n)
    <3> SUFFICES ASSUME NEW n \in Nat, \A m \in 0..(n - 1): P(m), count - n \in active
                 PROVE  count - n \in S
      OBVIOUS
    <3> DEFINE k == count - n
    <3>1. k \in 1..count
      BY DEF TypeOK
    (* Its neighbour above is met, and leads to it. *)
    <3>2. CASE prev[k] = 0
      <4>1. head = k
        BY <3>1, <3>2 DEF TypeOK, Linked, IsNext, IsPrev
      <4> QED BY <4>1, <2>1 DEF IsClosed
    <3>3. CASE prev[k] # 0
      <4> DEFINE p == prev[k]
      <4>1. p \in active /\ k < p /\ p \in 1..count
        BY <3>1, <3>3 DEF TypeOK, Linked, IsPrev
      <4>2. count - p \in 0..(n - 1) /\ count - (count - p) = p
        BY <3>1, <4>1 DEF TypeOK
      <4>3. p \in S
        BY <4>1, <4>2
      <4>4. next[p] = k
        <5>1. IsNext(p, next[p]) /\ IsPrev(k, p)
          BY <4>1 DEF Linked
        <5>2. next[p] \in 0..count /\ k <= next[p]
          BY <5>1, <4>1, <3>1 DEF IsNext, TypeOK
        <5>3. ~(k < next[p])
          BY <5>1, <5>2, <4>1, <3>1 DEF IsNext, IsPrev, TypeOK
        <5> QED BY <5>2, <5>3, <3>1 DEF TypeOK
      <4>5. next[p] \in S
        BY <4>3, <4>1, <2>1 DEF IsClosed
      <4> QED BY <4>4, <4>5
    <3> QED BY <3>2, <3>3
  <2> HIDE DEF P
  <2>3. \A n \in Nat: P(n)
    BY <2>2, GeneralNatInduction, IsaM("blast")
  <2>4. count - l \in Nat /\ count - (count - l) = l
    BY <1>2 DEF TypeOK
  <2> QED BY <2>3, <2>4, <1>2 DEF P
<1> QED BY <1>1, <1>2

LEMMA Step == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1>1. CASE Subscribe
  <2>1. TypeOK' /\ UpToDate'
    BY <1>1 DEF Inv, TypeOK, UpToDate, Subscribe
  <2>2. IsNext(count + 1, head)'
    BY <1>1 DEF Inv, TypeOK, Subscribe, IsNext
  <2>3. ASSUME NEW l \in active' PROVE IsNext(l, next[l])' /\ IsPrev(l, prev[l])'
    BY <1>1, <2>3 DEF Inv, TypeOK, Linked, Subscribe, IsNext, IsPrev
  <2> QED BY <2>1, <2>2, <2>3 DEF Inv, Linked
<1>2. ASSUME NEW l \in 1..count, Unsubscribe(l) PROVE Inv'
  <2>1. TypeOK' /\ UpToDate'
    BY <1>2 DEF Inv, TypeOK, UpToDate, Unsubscribe
  <2>2. IsNext(count + 1, head)'
    BY <1>2 DEF Inv, TypeOK, Linked, Unsubscribe, IsNext, IsPrev
  <2>3. ASSUME NEW k \in active' PROVE IsNext(k, next[k])'
    BY <1>2, <2>3 DEF Inv, TypeOK, Linked, Unsubscribe, IsNext, IsPrev
  <2>4. ASSUME NEW k \in active' PROVE IsPrev(k, prev[k])'
    BY <1>2, <2>4 DEF Inv, TypeOK, Linked, Unsubscribe, IsNext, IsPrev
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Inv, Linked
<1>3. ASSUME NEW v \in Value, Set(v) PROVE Inv'
  <2>1. Walk = active
    BY WalkMeetsActive DEF Inv
  <2>2. TypeOK' /\ UpToDate'
    BY <1>3, <2>1 DEF Inv, TypeOK, UpToDate, Set
  <2>3. Linked'
    BY <1>3 DEF Inv, Linked, Set, IsNext, IsPrev
  <2> QED BY <2>2, <2>3 DEF Inv
<1>4. CASE UNCHANGED vars
  BY <1>4 DEF vars, Inv, TypeOK, Linked, UpToDate, IsNext, IsPrev
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF Next

THEOREM Safety == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, Linked, UpToDate, IsNext, IsPrev
<1> QED BY <1>1, Step, PTL DEF Spec

THEOREM Reached == Spec => []WalkIsActive
<1>1. Inv => WalkIsActive
  BY WalkMeetsActive DEF Inv, WalkIsActive
<1> QED BY <1>1, Safety, PTL

THEOREM Unsubscribed == Spec => Silent
<1>1. Inv /\ [Next]_vars =>
        [\A l \in 1..count: l \notin active => known'[l] = known[l] /\ l \notin active']_vars
  <2> SUFFICES ASSUME Inv, Next, NEW l \in 1..count, l \notin active
               PROVE  known'[l] = known[l] /\ l \notin active'
    BY DEF vars
  <2>1. Walk = active
    BY WalkMeetsActive DEF Inv
  <2> QED BY <2>1 DEF Inv, TypeOK, Next, Subscribe, Unsubscribe, Set
<1> QED BY <1>1, Safety, PTL DEF Spec, Silent
=============================================================================
