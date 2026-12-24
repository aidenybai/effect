------------------------------ MODULE SplitProofs -----------------------------
EXTENDS Split, FiniteSetTheorems, TLAPS

LEMMA Finite ==
  ASSUME NEW S \in SUBSET (1..Elements)
  PROVE  IsFiniteSet(S) /\ Cardinality(S) \in Nat
BY Constants, FS_Interval, FS_Subset, FS_CardinalityType

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. \A s \in Sides : Waiting(s) = {} /\ Cardinality(Waiting(s)) = 0
    BY Constants, FS_EmptySet DEF Init, Waiting
  <2> QED BY <2>1, Constants DEF Init, Inv, TypeOK, NotStarted, RightSide, Ordered, NoGap,
             Backpressure, ClosedInv, DoneInv, Shown
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE Constants DEF Inv
  <2>1. ASSUME NEW f \in [1..Elements -> Sides], Start(f) PROVE Inv'
    <3>2. pulled = 0 /\ \A s \in Sides : Len(out[s]) = 0 /\ out[s] = <<>>
      BY <2>1 DEF Start, NotStarted
    <3>3. \A s \in Sides : Waiting(s)' = {} /\ Shown(s)' = {} /\ Cardinality(Waiting(s)') = 0
      BY <2>1, <3>2, FS_EmptySet DEF Start, Waiting, Shown
    <3>4. TypeOK' /\ NotStarted' /\ ClosedInv' /\ DoneInv'
      <4>1. sides' = f /\ UNCHANGED <<pulled, out, closed, done>>
            /\ sides = [x \in 1..Elements |-> 0]
        BY <2>1 DEF Start
      <4>2. TypeOK'
        BY <4>1 DEF TypeOK, Sides
      <4>3. ~closed /\ ~done
        BY <4>1 DEF NotStarted
      <4> QED BY <3>2, <4>1, <4>2, <4>3 DEF NotStarted, ClosedInv, DoneInv
    <3>5. RightSide' /\ Ordered' /\ NoGap' /\ Backpressure'
      <4>1. out' = out
        BY <2>1 DEF Start
      <4>2. RightSide' /\ Ordered'
        BY <3>2, <4>1 DEF RightSide, Ordered
      <4>3. NoGap'
        BY <3>3 DEF NoGap
      <4>4. Backpressure'
        BY <3>3 DEF Backpressure
      <4> QED BY <4>2, <4>3, <4>4
    <3> QED BY <3>4, <3>5
  <2>2. ASSUME Work PROVE Inv'
    <3>0. /\ sides /= [x \in 1..Elements |-> 0] /\ sides' = sides
          /\ Produce
          /\ out' = [s \in Sides |-> out'[s]]
          /\ \A s \in Sides : \/ out'[s] = out[s]
                             \/ \E x \in 1..pulled' : Consume(s, x) /\ out'[s] = Append(out[s], x)
          /\ closed' \in {closed, TRUE} /\ (closed' => pulled' = Elements)
          /\ done' \in BOOLEAN
          /\ done' => closed' /\ \A s \in Sides : Waiting(s)' = {}
      BY <2>2 DEF Work
    <3>1. /\ pulled \in 0..Elements /\ pulled' \in 0..Elements /\ pulled <= pulled'
          /\ sides' = sides
      BY <3>0 DEF Produce, TypeOK
    <3>2. ASSUME NEW s \in Sides
          PROVE  /\ out'[s] \in Seq(1..Elements)
                 /\ Shown(s) \subseteq Shown(s)'
                 /\ \A i \in 1..Len(out'[s]) : out'[s][i] <= pulled' /\ sides[out'[s][i]] = s
                 /\ \A i, j \in 1..Len(out'[s]) : i < j => out'[s][i] < out'[s][j]
                 /\ \A x \in Shown(s)' : \A y \in 1..(x - 1) : sides[y] = s => y \in Shown(s)'
      <4>1. /\ out[s] \in Seq(1..Elements)
            /\ \A i \in 1..Len(out[s]) : out[s][i] <= pulled /\ sides[out[s][i]] = s
            /\ \A i, j \in 1..Len(out[s]) : i < j => out[s][i] < out[s][j]
            /\ \A x \in Shown(s) : \A y \in 1..(x - 1) : sides[y] = s => y \in Shown(s)
        BY DEF TypeOK, RightSide, Ordered, NoGap
      <4>2. CASE out'[s] = out[s]
        <5>1. Shown(s)' = Shown(s)
          BY <4>2 DEF Shown
        <5> QED BY <3>1, <4>1, <4>2, <5>1
      <4>3. ASSUME NEW x \in 1..pulled',
                   sides[x] = s,
                   x \notin Shown(s),
                   \A y \in 1..(x - 1) : sides[y] = s => y \in Shown(s),
                   out'[s] = Append(out[s], x)
            PROVE  /\ out'[s] \in Seq(1..Elements)
                   /\ Shown(s) \subseteq Shown(s)'
                   /\ \A i \in 1..Len(out'[s]) : out'[s][i] <= pulled' /\ sides[out'[s][i]] = s
                   /\ \A i, j \in 1..Len(out'[s]) : i < j => out'[s][i] < out'[s][j]
                   /\ \A z \in Shown(s)' : \A y \in 1..(z - 1) : sides[y] = s => y \in Shown(s)'
        <5>1. /\ x \in 1..Elements /\ out'[s] \in Seq(1..Elements)
              /\ Len(out'[s]) = Len(out[s]) + 1 /\ out'[s][Len(out[s]) + 1] = x
              /\ \A i \in 1..Len(out[s]) : out'[s][i] = out[s][i]
          BY <3>1, <4>1, <4>3
        <5>2. Shown(s)' = Shown(s) \cup {x}
          BY <4>1, <5>1 DEF Shown
        <5>3. ASSUME NEW i \in 1..Len(out[s]) PROVE out[s][i] < x
          <6>1. out[s][i] \in Shown(s) /\ out[s][i] \in 1..Elements
            BY <4>1 DEF Shown
          <6>2. ASSUME x < out[s][i] PROVE FALSE
            BY <4>1, <4>3, <6>1, <6>2
          <6> QED BY <4>3, <5>1, <6>1, <6>2
        <5>4. \A i, j \in 1..Len(out'[s]) : i < j => out'[s][i] < out'[s][j]
          BY <4>1, <5>1, <5>3
        <5>5. \A i \in 1..Len(out'[s]) : out'[s][i] <= pulled' /\ sides[out'[s][i]] = s
          BY <3>1, <4>1, <4>3, <5>1
        <5>6. \A z \in Shown(s)' : \A y \in 1..(z - 1) : sides[y] = s => y \in Shown(s)'
          BY <4>1, <4>3, <5>2
        <5> QED BY <5>1, <5>2, <5>4, <5>5, <5>6
      <4> QED BY <3>0, <4>2, <4>3 DEF Consume
    <3>3. TypeOK'
      BY <3>0, <3>1, <3>2 DEF TypeOK
    <3>4. RightSide' /\ Ordered' /\ NoGap'
      BY <3>1, <3>2 DEF RightSide, Ordered, NoGap
    <3>5. NotStarted'
      BY <3>0, <3>1 DEF NotStarted, TypeOK
    <3>6. Backpressure'
      <4> SUFFICES ASSUME NEW s \in Sides PROVE Cardinality(Waiting(s)') <= Capacity + Chunk
        BY DEF Backpressure
      <4>1. Waiting(s) \in SUBSET (1..Elements) /\ Waiting(s)' \in SUBSET (1..Elements)
        BY <3>1 DEF Waiting
      <4>2. CASE pulled' = pulled
        <5>1. Waiting(s)' \subseteq Waiting(s)
          BY <3>1, <3>2, <4>2 DEF Waiting
        <5>2. Cardinality(Waiting(s)') <= Cardinality(Waiting(s))
          BY <4>1, <5>1, Finite, FS_Subset
        <5> QED BY <4>1, <5>2, Finite DEF Backpressure
      <4>3. CASE pulled' \in (pulled + 1)..(pulled + Chunk) /\ Cardinality(Waiting(s)) <= Capacity
        <5> DEFINE new == (pulled + 1)..pulled'
        <5>1. Waiting(s)' \subseteq Waiting(s) \cup new
          BY <3>1, <3>2 DEF Waiting
        <5>2. new \in SUBSET (1..Elements) /\ Cardinality(new) <= Chunk
          <6>1. pulled' - (pulled + 1) + 1 <= Chunk
            BY <3>1, <4>3
          <6>2. pulled + 1 \in Int /\ pulled' \in Int /\ pulled + 1 <= pulled'
            BY <3>1, <4>3
          <6>3. Cardinality(new) = pulled' - (pulled + 1) + 1
            BY <6>2, FS_Interval
          <6>4. new \in SUBSET (1..Elements)
            BY <3>1
          <6> QED BY <6>1, <6>3, <6>4
        <5>3. Cardinality(Waiting(s) \cup new) <= Cardinality(Waiting(s)) + Cardinality(new)
          <6> HIDE DEF new
          <6>1. Waiting(s) \cap new \in SUBSET (1..Elements)
            BY <4>1
          <6> QED BY <4>1, <5>2, <6>1, Finite, FS_Union
        <5>4. Cardinality(Waiting(s)') <= Cardinality(Waiting(s) \cup new)
          <6> HIDE DEF new
          <6>1. Waiting(s) \cup new \in SUBSET (1..Elements)
            BY <4>1, <5>2
          <6> QED BY <5>1, <6>1, Finite, FS_Subset
        <5>5. /\ Cardinality(Waiting(s)) \in Nat /\ Cardinality(Waiting(s)') \in Nat
              /\ Cardinality(new) \in Nat /\ Cardinality(Waiting(s) \cup new) \in Nat
          <6> HIDE DEF new
          <6> QED BY <4>1, <5>2, Finite
        <5> HIDE DEF new
        <5> QED BY <4>3, <5>2, <5>3, <5>4, <5>5
      <4> QED BY <3>0, <4>2, <4>3 DEF Produce
    <3>7. ClosedInv' /\ DoneInv'
      BY <3>0, <3>1 DEF ClosedInv, DoneInv
    <3> QED BY <3>3, <3>4, <3>5, <3>6, <3>7
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars, TypeOK, NotStarted, RightSide, Ordered, NoGap, Backpressure, ClosedInv,
       DoneInv, Waiting, Shown
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](RightSide /\ Ordered /\ Backpressure /\ NothingLost)
<1>1. Inv => RightSide /\ Ordered /\ Backpressure /\ NothingLost
  BY DEF Inv, DoneInv, Waiting, NothingLost, TypeOK
<1> QED BY <1>1, Inductive, PTL
===============================================================================
