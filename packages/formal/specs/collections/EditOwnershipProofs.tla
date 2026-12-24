------------------------- MODULE EditOwnershipProofs -------------------------
EXTENDS EditOwnership, TLAPS

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, NoLaterStamp, OwnedByOne, Never
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK, NoLaterStamp, OwnedByOne, Never
  <2>1. ASSUME NEW m \in Maps, Write(m) PROVE Inv'
    <3>1. PICK written \in SUBSET Owned(m), new \in SUBSET Fresh, kept \in SUBSET tree[m] :
            /\ data' = [n \in Nodes |-> IF n \in written \cup new THEN 1 - data[n] ELSE data[n]]
            /\ stamp' = [n \in Nodes |-> IF n \in new THEN edit[m] ELSE stamp[n]]
            /\ tree' = [tree EXCEPT ![m] = kept \cup new]
      BY <2>1 DEF Write
    <3>2. UNCHANGED <<edit, open>> /\ open[m]
      BY <2>1 DEF Write
    <3>3. TypeOK'
      BY <3>1, <3>2 DEF Fresh
    <3>4. NoLaterStamp'
      BY <3>1, <3>2 DEF Fresh
    <3>5. OwnedByOne'
      BY <3>1, <3>2 DEF Fresh
    <3> QED BY <3>3, <3>4, <3>5
  <2>2. ASSUME NEW m \in Maps, NEW result \in Maps, Copy(m, result) PROVE Inv'
    <3>1. PICK new \in SUBSET Fresh, kept \in SUBSET tree[m] :
            /\ data' = [n \in Nodes |-> IF n \in new THEN 1 - data[n] ELSE data[n]]
            /\ stamp' = [n \in Nodes |-> IF n \in new THEN -1 ELSE stamp[n]]
            /\ tree' = [tree EXCEPT ![result] = kept \cup new]
      BY <2>2 DEF Copy
    <3>2. /\ edit' = [edit EXCEPT ![result] = edit[m]]
          /\ open' = [open EXCEPT ![result] = FALSE]
          /\ ~open[m]
      BY <2>2 DEF Copy
    <3>3. TypeOK'
      BY <3>1, <3>2 DEF Fresh
    <3>4. NoLaterStamp'
      BY <3>1, <3>2 DEF Fresh
    <3>5. OwnedByOne'
      BY <3>1, <3>2 DEF Fresh
    <3> QED BY <3>3, <3>4, <3>5
  <2>3. ASSUME NEW m \in Maps, NEW result \in Maps, Begin(m, result) PROVE Inv'
    BY <2>3 DEF Begin
  <2>4. ASSUME NEW m \in Maps, End(m) PROVE Inv'
    BY <2>4 DEF End
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Isolation == Spec => [][Isolated]_vars
<1>1. Inv /\ [Next]_vars => [Isolated]_vars
  <2> SUFFICES ASSUME Inv, Next PROVE Isolated
    OBVIOUS
  <2> USE DEF Inv, TypeOK, NoLaterStamp, OwnedByOne
  <2>1. ASSUME NEW m \in Maps, Write(m) PROVE Isolated
    <3>1. open[m]
      BY <2>1 DEF Write
    <3>2. ASSUME NEW other \in Maps, other # m, NEW n \in tree[other] PROVE data'[n] = data[n]
      BY <2>1, <3>1, <3>2 DEF Write, Owned, Fresh
    <3> QED BY <2>1, <3>1, <3>2 DEF Isolated
  <2>2. ASSUME NEW m \in Maps, NEW result \in Maps, Copy(m, result) PROVE Isolated
    <3>1. ASSUME NEW other \in Maps, NEW n \in tree[other] PROVE data'[n] = data[n]
      BY <2>2 DEF Copy, Fresh
    <3> QED BY <3>1 DEF Isolated
  <2>3. ASSUME NEW m \in Maps, NEW result \in Maps, Begin(m, result) PROVE Isolated
    BY <2>3 DEF Begin, Isolated
  <2>4. ASSUME NEW m \in Maps, End(m) PROVE Isolated
    BY <2>4 DEF End, Isolated
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1> QED BY <1>1, Inductive, PTL DEF Spec
=============================================================================
