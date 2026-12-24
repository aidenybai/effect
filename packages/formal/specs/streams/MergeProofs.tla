----------------------------- MODULE MergeProofs -----------------------------
EXTENDS Merge, TLAPS

LEMMA Types ==
  /\ Len0 \in [Sides -> Nat]
  /\ Needed \in [Strategies \cup {"none"} -> SUBSET SUBSET Sides]
  /\ Needed["none"] = {}
BY Constants DEF Len0, Needed, Sides, Strategies

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY Types DEF Init, Inv, TypeOK, Counters, DoneInv, ShownInv, Ordered
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE Types DEF Inv, TypeOK, Counters, DoneInv, Halted
  <2>0. ASSUME NEW k \in Strategies, Start(k) PROVE Inv'
    BY <2>0 DEF Start, ShownInv, Ordered
  <2>1. ASSUME NEW s \in Sides, Offer(s) PROVE Inv'
    BY <2>1 DEF Offer, ShownInv, Ordered
  <2>2. ASSUME NEW s \in Sides, Take(s) \/ HandOver(s) PROVE Inv'
    <3>1. /\ Len(out') = Len(out) + 1
          /\ Len(out) \in Nat
          /\ out'[Len(out) + 1] = <<s, taken[s] + 1>>
          /\ \A i \in 1..Len(out) : out'[i] = out[i]
          /\ out' \in Seq(Sides \X Nat)
      BY <2>2 DEF Take, HandOver, HandOver
    <3>2. (TypeOK /\ Counters /\ DoneInv)'
      BY <2>2, <3>1 DEF Take, HandOver, HandOver
    <3>3. \A i \in 1..Len(out) : out[i] \in Sides \X Nat
      OBVIOUS
    <3>4. ShownInv'
      <4>1. \A i \in 1..Len(out') : out'[i][2] \in 1..taken'[out'[i][1]]
        BY <2>2, <3>1, <3>3 DEF Take, HandOver, ShownInv
      <4>2. ASSUME NEW t \in Sides, NEW n \in 1..taken'[t]
            PROVE \E i \in 1..Len(out') : out'[i] = <<t, n>>
        <5>1. CASE t = s /\ n = taken[s] + 1
          BY <3>1, <5>1
        <5>2. CASE ~(t = s /\ n = taken[s] + 1)
          <6>1. n \in 1..taken[t]
            BY <2>2, <5>2 DEF Take, HandOver, HandOver
          <6>2. PICK i \in 1..Len(out) : out[i] = <<t, n>>
            BY <6>1 DEF ShownInv
          <6> QED BY <6>2, <3>1
        <5> QED BY <5>1, <5>2
      <4> QED BY <4>1, <4>2 DEF ShownInv
    <3>5. Ordered'
      BY <2>2, <3>1, <3>3 DEF Take, HandOver, ShownInv, Ordered
    <3> QED BY <3>2, <3>4, <3>5
  <2>3. ASSUME NEW C \in SUBSET Sides, NEW S \in SUBSET Sides, NEW now \in BOOLEAN,
               Settle(C, S, now)
        PROVE  Inv'
    BY <2>3 DEF Settle, ShownInv, Ordered
  <2>5. ASSUME NEW S \in SUBSET Sides, NEW now \in BOOLEAN, Interrupt(S, now)
        PROVE  Inv'
    BY <2>5 DEF Interrupt, ShownInv, Ordered
  <2>7. CASE UNCHANGED vars
    BY <2>7 DEF vars, ShownInv, Ordered
  <2> QED BY <2>0, <2>1, <2>2, <2>3, <2>5, <2>7 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](Backpressure /\ NothingLost /\ ClosedAtTheEnd)
<1>1. Inv => Backpressure /\ NothingLost /\ ClosedAtTheEnd
  <2> SUFFICES ASSUME Inv PROVE Backpressure /\ NothingLost /\ ClosedAtTheEnd
    OBVIOUS
  <2> USE Types DEF Inv, TypeOK, Counters
  <2>1. Backpressure
    BY DEF Backpressure
  <2>2. NothingLost
    <3> SUFFICES ASSUME done, ~interrupted
                 PROVE \E S \in Needed[strategy] : \A s \in S : \A n \in 1..Len0[s] :
                         \E i \in 1..Len(out) : out[i] = <<s, n>>
      BY DEF NothingLost
    <3>1. PICK S \in Needed[strategy] : S \subseteq complete
      BY DEF DoneInv, Halted
    <3>2. \A s \in S : s \in Sides /\ taken[s] = Len0[s]
      BY <3>1
    <3> QED BY <3>1, <3>2 DEF ShownInv
  <2>3. ClosedAtTheEnd
    BY DEF ClosedAtTheEnd, DoneInv
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>1, Inductive, PTL

(* A strategy that needs one side never waits for the other one.           *)
THEOREM EitherSideHalts ==
  ASSUME NEW s \in Sides, strategy = s \/ strategy = "either", s \in complete
  PROVE  Halted
  BY DEF Halted, Needed, Sides, Strategies
==============================================================================
