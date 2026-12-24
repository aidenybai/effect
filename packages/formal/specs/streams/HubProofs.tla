------------------------------- MODULE HubProofs ------------------------------
EXTENDS Hub, TLAPS

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY Constants DEF Init, Inv, TypeOK, SameElements, Backpressure, Complete, ClosedInv, NotStarted, Ids
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE Constants DEF Inv
  <2>1. ASSUME NEW q \in [Ids -> 1..Elements], Start(q) PROVE Inv'
    <3>1. \A c \in Ids : Len(out[c]) = 0
      BY <2>1 DEF Start, TypeOK, SameElements, NotStarted
    <3> QED BY <2>1, <3>1 DEF Start, TypeOK, SameElements, Backpressure, Complete, ClosedInv, NotStarted
  <2>2. ASSUME Work PROVE Inv'
    <3>1. pulled' \in 0..Elements /\ pulled <= pulled' /\ quota' = quota
      BY <2>2 DEF Work, Produce, TypeOK
    <3>2. ASSUME NEW c \in Ids
          PROVE  /\ out'[c] \in Seq(Nat)
                 /\ Len(out[c]) <= Len(out'[c])
                 /\ Len(out'[c]) <= pulled'
                 /\ Len(out'[c]) <= quota[c]
                 /\ \A i \in 1..Len(out'[c]) : out'[c][i] = i
      <4>1. out[c] \in Seq(Nat) /\ Len(out[c]) <= pulled /\ Len(out[c]) <= quota[c]
            /\ \A i \in 1..Len(out[c]) : out[c][i] = i
        BY DEF TypeOK, SameElements
      <4>2. CASE out'[c] = out[c]
        BY <3>1, <4>1, <4>2 DEF TypeOK
      <4>3. CASE /\ Len(out[c]) < quota[c] /\ Len(out[c]) < pulled'
                 /\ out'[c] = Append(out[c], Len(out[c]) + 1)
        BY <3>1, <4>1, <4>3 DEF TypeOK
      <4> QED BY <2>2, <4>2, <4>3 DEF Work, Consume
    <3>3. TypeOK'
      <4>1. PICK next \in [Ids -> 0..1] :
              out' = [c \in Ids |-> IF next[c] = 1 THEN Append(out[c], Len(out[c]) + 1) ELSE out[c]]
        BY <2>2 DEF Work
      <4>2. out' \in [Ids -> Seq(Nat)]
        BY <4>1, <3>2
      <4> QED BY <2>2, <3>1, <4>2 DEF Work, TypeOK
    <3>4. SameElements'
      BY <3>1, <3>2 DEF SameElements
    <3>5. Backpressure'
      <4> SUFFICES ASSUME NEW c \in Ids, ~ended'[c]
                   PROVE  pulled' <= Len(out'[c]) + Capacity + 1
        BY DEF Backpressure
      <4>1. ~ended[c]
        BY <2>2 DEF Work, Consume
      <4>2. pulled' <= Len(out[c]) + Capacity + 1
        BY <2>2, <4>1 DEF Work, Produce, Backpressure
      <4>3. Len(out[c]) \in Nat /\ Len(out'[c]) \in Nat
        BY <3>2 DEF TypeOK
      <4> QED BY <3>1, <3>2, <4>2, <4>3
    <3>6. Complete' /\ ClosedInv' /\ NotStarted'
      BY <2>2, <3>1 DEF Work, Consume, Complete, ClosedInv, NotStarted
    <3> QED BY <3>3, <3>4, <3>5, <3>6
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars, TypeOK, SameElements, Backpressure, Complete, ClosedInv, NotStarted
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](SameElements /\ Backpressure /\ Complete)
BY Inductive, PTL DEF Inv
===============================================================================
