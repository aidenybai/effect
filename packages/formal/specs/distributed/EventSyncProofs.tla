--------------------------- MODULE EventSyncProofs ---------------------------
EXTENDS EventSync, TLAPS

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, NoDuplicates, NoHoles, NothingLost, CursorIsExact
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK
  <2>1. ASSUME NEW c \in Clients, NEW e \in Entries, Write(c, e) PROVE Inv'
    <3> USE <2>1 DEF Write
    <3>1. TypeOK' /\ NoDuplicates' /\ NoHoles'
      BY DEF NoDuplicates, NoHoles
    <3>2. NothingLost'
      BY DEF NothingLost
    <3>3. CursorIsExact'
      BY DEF CursorIsExact
    <3> QED BY <3>1, <3>2, <3>3
  <2>2. ASSUME NEW c \in Clients, NEW e \in Entries, Upload(c, e) PROVE Inv'
    BY <2>2 DEF Upload, NoDuplicates, NoHoles, NothingLost, CursorIsExact
  <2>3. ASSUME NEW c \in Clients, NEW e \in Entries, Receive(c, e) PROVE Inv'
    <3> USE <2>3 DEF Receive
    <3>1. TypeOK' /\ NoDuplicates'
      BY DEF NoDuplicates
    <3>2. NoHoles'
      <4>1. CASE sequence[e] # 0
        BY <4>1 DEF NoHoles
      <4>2. CASE sequence[e] = 0
        <5> SUFFICES ASSUME NEW n \in 1..last' PROVE \E d \in Entries : sequence'[d] = n
          BY DEF NoHoles
        <5>1. CASE n = last + 1
          BY <4>2, <5>1
        <5>2. CASE n # last + 1
          <6>0. n \in 1..last
            BY <4>2, <5>2
          <6>1. PICK d \in Entries : sequence[d] = n
            BY <6>0 DEF NoHoles
          <6>2. d # e
            BY <4>2, <6>1
          <6> QED BY <4>2, <6>1, <6>2
        <5> QED BY <5>1, <5>2
      <4> QED BY <4>1, <4>2
    <3>3. NothingLost'
      BY DEF NothingLost
    <3>4. CursorIsExact'
      BY DEF CursorIsExact
    <3> QED BY <3>1, <3>2, <3>3, <3>4
  <2>4. ASSUME NEW c \in Clients, NEW e \in Entries, Acknowledge(c, e) PROVE Inv'
    BY <2>4 DEF Acknowledge, NoDuplicates, NoHoles, NothingLost, CursorIsExact
  <2>5. ASSUME NEW c \in Clients, NEW e \in Entries, Import(c, e) PROVE Inv'
    <3> USE <2>5 DEF Import
    <3>1. TypeOK' /\ NoDuplicates' /\ NoHoles'
      BY DEF NoDuplicates, NoHoles
    <3>2. NothingLost'
      BY DEF NothingLost
    <3>3. CursorIsExact'
      BY DEF CursorIsExact, NoDuplicates
    <3> QED BY <3>1, <3>2, <3>3
  <2>6. CASE UNCHANGED vars
    BY <2>6 DEF vars, NoDuplicates, NoHoles, NothingLost, CursorIsExact
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](NoDuplicates /\ NothingLost /\ CursorIsExact /\ Converges)
<1>1. Inv => Converges
  <2> SUFFICES ASSUME Inv, \A c \in Clients : pending[c] = {} /\ cursor[c] = last,
                      NEW c \in Clients, NEW d \in Clients, NEW e \in Entries, e \in journal[c]
               PROVE  e \in journal[d]
    BY DEF Converges, Inv, TypeOK
  <2>1. sequence[e] \in Nat /\ sequence[e] # 0
    BY DEF Inv, TypeOK, NothingLost
  <2>2. sequence[e] \in 1..cursor[d]
    BY <2>1 DEF Inv, TypeOK, NoDuplicates
  <2> QED BY <2>2 DEF Inv, CursorIsExact
<1>2. Inv => NoDuplicates /\ NothingLost /\ CursorIsExact
  BY DEF Inv
<1> QED BY <1>1, <1>2, Inductive, PTL
===============================================================================
