------------------------------ MODULE PoolProofs ------------------------------
EXTENDS Pool, FiniteSetTheorems, TLAPS

LEMMA IdsFinite == IsFiniteSet(Ids)
BY Constants, FS_Interval DEF Ids

LEMMA RunningFinite ==
  ASSUME NEW S \in SUBSET Ids
  PROVE  IsFiniteSet(S) /\ Cardinality(S) \in Nat
BY IdsFinite, FS_Subset, FS_CardinalityType

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. Running = {} /\ Cardinality(Running) = 0
    BY FS_EmptySet DEF Init, Running
  <2> QED BY <2>1, Constants DEF Init, Inv, TypeOK, Counters, ShownInv, Ordered, InputOrder,
             NeverAboveTheLimit, Backpressure, DoneInv, Room, Ids
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE Constants DEF Inv
  <2>1. ASSUME NEW k \in Kinds, NEW s \in [Ids -> 0..Length], Start(k, s) PROVE Inv'
    <3>1. TypeOK'
      BY <2>1 DEF Start, OuterStep, TypeOK, Ids
    <3>2. Counters'
      BY <2>1 DEF Start, OuterStep, TypeOK, Counters, Kinds
    <3>3. (ShownInv /\ Ordered)'
      BY <2>1 DEF Start, ShownInv, Ordered
    <3>4. Len(out) = 0
      <4>1. ASSUME Len(out) /= 0 PROVE FALSE
        <5>1. 1 \in 1..Len(out) /\ out[1] \in Ids \X Nat
          BY <4>1 DEF TypeOK
        <5>2. out[1][2] \in 1..taken[out[1][1]] /\ taken[out[1][1]] = 0
          BY <2>1, <5>1 DEF Start, ShownInv, Counters, TypeOK
        <5> QED BY <5>2
      <4> QED BY <4>1
    <3>5. InputOrder'
      BY <2>1, <3>4 DEF Start, InputOrder
    <3>6. NeverAboveTheLimit'
      BY <2>1 DEF Start, OuterStep, NeverAboveTheLimit, Running
    <3>7. Backpressure'
      BY <2>1 DEF Start, Backpressure, Room, TypeOK, Kinds
    <3>8. DoneInv'
      BY <2>1 DEF Start, OuterStep, DoneInv, Running, TypeOK, Counters
    <3> QED BY <3>1, <3>2, <3>3, <3>5, <3>6, <3>7, <3>8
  <2>2. ASSUME Work PROVE Inv'
    <3>1. /\ ended' \in SUBSET Ids /\ ended \subseteq ended'
          /\ pulled' \in [Ids -> Nat]
          /\ \A i \in Ids : pulled[i] <= pulled'[i] /\ pulled'[i] <= size[i]
          /\ \A i \in ended' \ ended : pulled'[i] = size[i]
          /\ \A i \in ended : pulled'[i] = pulled[i]
      BY <2>2 DEF Work, ChildStep, TypeOK, Counters
    <3>2. /\ outer' \in 0..Children
          /\ begun' \in SUBSET Ids /\ begun \subseteq begun' /\ ended' \subseteq begun'
      BY <2>2, <3>1 DEF Work, OuterStep, TypeOK, Ids
    <3>3. /\ UNCHANGED <<kind, size, interrupted>> /\ ~interrupted /\ kind /= "none"
          /\ done' \in BOOLEAN
      BY <2>2 DEF Work
    <3>6. NeverAboveTheLimit'
      <4>1. CASE begun' = begun
        <5>1. Running' \subseteq Running /\ Running \in SUBSET Ids
          BY <3>1, <4>1 DEF Running, TypeOK
        <5>2. Cardinality(Running') <= Cardinality(Running)
          BY <5>1, RunningFinite, FS_Subset
        <5>3. Cardinality(Running') \in Nat /\ Cardinality(Running) \in Nat
          BY <5>1, RunningFinite
        <5> QED BY <5>2, <5>3 DEF NeverAboveTheLimit
      <4>2. CASE begun' /= begun
        BY <2>2, <4>2 DEF Work, OuterStep, NeverAboveTheLimit, Running
      <4> QED BY <4>1, <4>2
    <3>7. Backpressure'
      BY <2>2, <3>3 DEF Work, ConsumerStep, Backpressure, Room, TypeOK
    <3>8. DoneInv'
      BY <2>2, <3>1, <3>2, <3>3 DEF Work, DoneInv, Running
    <3>4. CASE UNCHANGED <<taken, out>> /\ ahead' = ahead + (IF pulled' = pulled THEN 0 ELSE 1)
      <4>1. TypeOK'
        BY <3>1, <3>2, <3>3, <3>4 DEF TypeOK
      <4>2. Counters'
        BY <2>2, <3>1, <3>2, <3>3, <3>4 DEF Work, OuterStep, TypeOK, Counters
      <4>3. (ShownInv /\ Ordered /\ InputOrder)'
        BY <3>3, <3>4 DEF ShownInv, Ordered, InputOrder
      <4> QED BY <4>1, <4>2, <4>3, <3>6, <3>7, <3>8
    <3>5. ASSUME NEW i \in Ids,
                 taken[i] < pulled'[i],
                 kind = "ordered" => i = Len(out) + 1,
                 taken' = [taken EXCEPT ![i] = @ + 1],
                 out' = Append(out, <<i, taken[i] + 1>>),
                 ahead' = ahead + (IF pulled' = pulled THEN 0 ELSE 1) - 1
          PROVE  Inv'
      <4>0. /\ Len(out') = Len(out) + 1 /\ Len(out) \in Nat
            /\ out'[Len(out) + 1] = <<i, taken[i] + 1>>
            /\ \A j \in 1..Len(out) : out'[j] = out[j] /\ out[j] \in Ids \X Nat
            /\ out' \in Seq(Ids \X Nat)
        BY <3>5 DEF TypeOK
      <4>1. TypeOK'
        BY <3>1, <3>2, <3>3, <3>5, <4>0 DEF TypeOK
      <4>2. Counters'
        BY <2>2, <3>1, <3>2, <3>3, <3>5 DEF Work, OuterStep, TypeOK, Counters
      <4>3. ShownInv'
        <5>1. \A j \in 1..Len(out') : out'[j][2] \in 1..taken'[out'[j][1]]
          BY <3>5, <4>0 DEF ShownInv, TypeOK
        <5>2. ASSUME NEW t \in Ids, NEW n \in 1..taken'[t]
              PROVE  \E j \in 1..Len(out') : out'[j] = <<t, n>>
          <6>1. CASE t = i /\ n = taken[i] + 1
            BY <4>0, <6>1
          <6>2. CASE ~(t = i /\ n = taken[i] + 1)
            <7>1. n \in 1..taken[t]
              BY <3>5, <6>2 DEF TypeOK
            <7>2. PICK j \in 1..Len(out) : out[j] = <<t, n>>
              BY <7>1 DEF ShownInv
            <7> QED BY <7>2, <4>0
          <6> QED BY <6>1, <6>2
        <5> QED BY <5>1, <5>2 DEF ShownInv
      <4>4. Ordered'
        BY <3>5, <4>0 DEF ShownInv, Ordered, TypeOK
      <4>5. InputOrder'
        BY <3>3, <3>5, <4>0 DEF InputOrder
      <4> QED BY <4>1, <4>2, <4>3, <4>4, <4>5, <3>6, <3>7, <3>8
    <3> QED BY <2>2, <3>4, <3>5 DEF Work, ConsumerStep
  <2>3. ASSUME Interrupt PROVE Inv'
    <3>1. Running' \subseteq Running /\ Running \in SUBSET Ids
      BY <2>3 DEF Interrupt, Running, TypeOK
    <3>2. Cardinality(Running') <= Cardinality(Running)
      BY <3>1, RunningFinite, FS_Subset
    <3>3. Cardinality(Running') \in Nat /\ Cardinality(Running) \in Nat
      BY <3>1, RunningFinite
    <3>4. NeverAboveTheLimit'
      BY <3>2, <3>3 DEF NeverAboveTheLimit
    <3> QED BY <2>3, <3>4 DEF Interrupt, TypeOK, Counters, ShownInv, Ordered, InputOrder,
            Backpressure, DoneInv, Room, Running
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars, TypeOK, Counters, ShownInv, Ordered, InputOrder, NeverAboveTheLimit,
       Backpressure, DoneInv, Room, Running
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](NeverAboveTheLimit /\ Backpressure /\ NothingLost /\ InputOrder)
<1>1. Inv => NeverAboveTheLimit /\ Backpressure /\ NothingLost /\ InputOrder
  BY DEF Inv, NothingLost, DoneInv, ShownInv
<1> QED BY <1>1, Inductive, PTL
===============================================================================
