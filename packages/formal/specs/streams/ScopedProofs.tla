------------------------------ MODULE ScopedProofs ----------------------------
EXTENDS Scoped, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE Constants DEF States
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, Nested, OneAtATime, InOrder, NothingOpen, Honest, Counts
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv
  <2>0. Total \in Nat
    BY DEF Total
  <2>1. CASE Start
    BY <2>0, <2>1 DEF Start, TypeOK, Nested, OneAtATime, InOrder, NothingOpen, Honest, Counts
  <2>2. ASSUME Work PROVE Inv'
    <3>1. /\ TypeOK' /\ Nested' /\ OneAtATime' /\ InOrder'
      <4>1. /\ limit' = limit /\ failure' = failure /\ interrupted' = interrupted
            /\ seen' \in Nat
        BY <2>2 DEF Work, TypeOK
      <4>2. result' \in {"none", "success", "failure", "interrupted"}
        BY <2>2 DEF Work, Finish, TypeOK
      <4>3. CASE OpenOuter
        BY <4>1, <4>2, <4>3 DEF OpenOuter, TypeOK, Nested, OneAtATime, InOrder
      <4>4. CASE CloseOuter
        BY <4>1, <4>2, <4>4 DEF CloseOuter, TypeOK, Nested, OneAtATime, InOrder
      <4>5. ASSUME NEW i \in Ids, OpenInner(i) PROVE (TypeOK /\ Nested /\ OneAtATime /\ InOrder)'
        <5>1. /\ inner[i] = "new" /\ outer = "open" /\ inner' = [inner EXCEPT ![i] = "open"]
              /\ \A j \in 1..(i - 1) : inner[j] = "closed"
              /\ UNCHANGED <<outer, pulled, failed>>
          BY <4>5 DEF OpenInner
        <5>2. ASSUME NEW j \in Ids PROVE (j < i => inner[j] = "closed") /\ (j > i => inner[j] = "new")
          <6>1. CASE j < i
            BY <5>1, <6>1 DEF Ids
          <6>2. CASE j > i
            BY <5>1, <6>2 DEF InOrder, Ids
          <6> QED BY <6>1, <6>2 DEF Ids
        <5>3. inner' \in [Ids -> States] /\ \A j \in Ids : inner'[j] = IF j = i THEN "open" ELSE inner[j]
          BY <5>1 DEF TypeOK
        <5>4. TypeOK' /\ Nested'
          BY <4>1, <4>2, <5>1, <5>3 DEF TypeOK, Nested
        <5>5. OneAtATime'
          BY <5>2, <5>3 DEF OneAtATime, Ids
        <5>6. InOrder'
          BY <5>2, <5>3 DEF InOrder, Ids
        <5> QED BY <5>4, <5>5, <5>6
      <4>6. ASSUME NEW i \in Ids, Pull(i) PROVE (TypeOK /\ Nested /\ OneAtATime /\ InOrder)'
        BY <4>1, <4>2, <4>6 DEF Pull, TypeOK, Nested, OneAtATime, InOrder
      <4>7. ASSUME NEW i \in Ids, CloseInner(i) PROVE (TypeOK /\ Nested /\ OneAtATime /\ InOrder)'
        BY <4>1, <4>2, <4>7 DEF CloseInner, TypeOK, Nested, OneAtATime, InOrder
      <4>8. CASE UNCHANGED <<outer, inner, pulled, failed>>
        BY <4>1, <4>2, <4>8 DEF TypeOK, Nested, OneAtATime, InOrder
      <4> QED BY <2>2, <4>3, <4>4, <4>5, <4>6, <4>7, <4>8 DEF Work, Resource
    <3>2. /\ NothingOpen' /\ Honest' /\ Counts'
      BY <2>0, <2>2, <3>1 DEF Work, Finish, NothingOpen, Honest, Counts, TypeOK
    <3> QED BY <3>1, <3>2
  <2>3. CASE Interrupt
    BY <2>3 DEF Interrupt, Finish, TypeOK, Nested, OneAtATime, InOrder, NothingOpen, Honest, Counts
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars, TypeOK, Nested, OneAtATime, InOrder, NothingOpen, Honest, Counts
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](Nested /\ OneAtATime /\ InOrder /\ NothingOpen /\ Honest)
BY Inductive, PTL DEF Inv
===============================================================================
