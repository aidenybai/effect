------------------------------ MODULE SwitchProofs ----------------------------
EXTENDS Switch, TLAPS

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY Constants DEF Init, Inv, TypeOK, Counters, ShownInv, Ordered, NoneAfterANewer, DoneInv, Ids
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE Constants DEF Inv
  <2>1. ASSUME Switch PROVE Inv'
    <3>1. current' \in Ids /\ current < current' /\ running' = TRUE
          /\ UNCHANGED <<pulled, taken, out, done>>
      BY <2>1 DEF Switch, TypeOK, Ids
    <3>2. ~done
      BY <3>1 DEF DoneInv, Ids
    <3> QED BY <3>1, <3>2 DEF TypeOK, Counters, ShownInv, Ordered, NoneAfterANewer, DoneInv, Ids
  <2>2. ASSUME Work PROVE Inv'
    <3>1. /\ current' = current /\ running' \in BOOLEAN /\ (running' => running)
          /\ done' \in BOOLEAN
          /\ running /\ ~running' /\ current = Children => pulled'[Children] = Length
          /\ done' => current = Children /\ ~running' /\ taken'[Children] = pulled'[Children]
      BY <2>2 DEF Work, TypeOK
    <3>2. /\ pulled' \in [Ids -> 0..Length]
          /\ \A i \in Ids : pulled[i] <= pulled'[i] /\ (i > current => pulled'[i] = 0)
          /\ ~running => pulled' = pulled
      BY <2>2 DEF Work, ChildStep, TypeOK, Counters, Ids
    <3>3. Children \in Ids
      BY DEF Ids
    <3>4. ASSUME \A i \in Ids : taken'[i] <= pulled'[i] PROVE Counters' /\ DoneInv'
      <4>1. Counters'
        BY <3>1, <3>2, <3>3, <3>4 DEF Counters, TypeOK
      <4> QED BY <3>1, <3>2, <3>3, <4>1 DEF Counters, DoneInv, TypeOK
    <3>5. CASE UNCHANGED <<taken, out>>
      <4>1. \A i \in Ids : taken'[i] <= pulled'[i]
        BY <3>2, <3>5 DEF Counters, TypeOK
      <4> QED BY <3>1, <3>2, <3>4, <3>5, <4>1 DEF TypeOK, ShownInv, Ordered, NoneAfterANewer
    <3>6. ASSUME NEW i \in Ids,
                 taken[i] < pulled'[i],
                 \A j \in Ids : j > i => taken[j] = 0,
                 taken' = [taken EXCEPT ![i] = @ + 1],
                 out' = Append(out, <<i, taken[i] + 1>>)
          PROVE  Inv'
      <4>1. /\ taken' \in [Ids -> 0..Length]
            /\ \A j \in Ids : taken'[j] = IF j = i THEN taken[i] + 1 ELSE taken[j]
        BY <3>2, <3>6 DEF TypeOK
      <4>2. /\ Len(out') = Len(out) + 1 /\ Len(out) \in Nat
            /\ out'[Len(out) + 1] = <<i, taken[i] + 1>>
            /\ \A j \in 1..Len(out) : out'[j] = out[j] /\ out[j] \in Ids \X (1..Length)
        BY <3>6 DEF TypeOK
      <4>3. TypeOK'
        <5>1. <<i, taken[i] + 1>> \in Ids \X (1..Length)
          BY <3>2, <3>6 DEF TypeOK
        <5>2. out' \in Seq(Ids \X (1..Length))
          BY <3>6, <5>1 DEF TypeOK
        <5> QED BY <3>1, <3>2, <4>1, <5>2 DEF TypeOK
      <4>4. Counters' /\ DoneInv'
        BY <3>2, <3>4, <3>6, <4>1 DEF Counters, TypeOK
      <4>5. ShownInv'
        <5>1. \A j \in 1..Len(out') : out'[j][2] <= taken'[out'[j][1]]
          BY <4>1, <4>2 DEF ShownInv, TypeOK
        <5>2. ASSUME NEW t \in Ids, NEW n \in 1..taken'[t]
              PROVE  \E j \in 1..Len(out') : out'[j] = <<t, n>>
          <6>1. CASE t = i /\ n = taken[i] + 1
            BY <4>2, <6>1
          <6>2. CASE ~(t = i /\ n = taken[i] + 1)
            <7>1. n \in 1..taken[t]
              BY <4>1, <6>2 DEF TypeOK
            <7>2. PICK j \in 1..Len(out) : out[j] = <<t, n>>
              BY <7>1 DEF ShownInv
            <7> QED BY <7>2, <4>2
          <6> QED BY <6>1, <6>2
        <5> QED BY <5>1, <5>2 DEF ShownInv
      <4>6. Ordered'
        BY <4>1, <4>2 DEF ShownInv, Ordered, TypeOK
      <4>7. NoneAfterANewer'
        <5>1. ASSUME NEW j \in 1..Len(out) PROVE out[j][1] <= i
          <6>1. out[j][1] \in Ids /\ out[j][2] >= 1 /\ out[j][2] <= taken[out[j][1]]
            BY <4>2 DEF ShownInv
          <6> QED BY <3>6, <6>1 DEF Ids, TypeOK
        <5> QED BY <4>2, <5>1 DEF NoneAfterANewer, Ids
      <4> QED BY <4>3, <4>4, <4>5, <4>6, <4>7
    <3> QED BY <2>2, <3>5, <3>6 DEF Work, ConsumerStep
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars, TypeOK, Counters, ShownInv, Ordered, NoneAfterANewer, DoneInv
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](Ordered /\ NoneAfterANewer /\ LastIsComplete)
<1>1. Inv => Ordered /\ NoneAfterANewer /\ LastIsComplete
  BY Constants DEF Inv, DoneInv, ShownInv, LastIsComplete, Ids
<1> QED BY <1>1, Inductive, PTL
===============================================================================
