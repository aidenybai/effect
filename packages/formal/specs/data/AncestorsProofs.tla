-------------------------- MODULE AncestorsProofs --------------------------
EXTENDS Ancestors, TLAPS

Distinct(s) == \A i, j \in 1..Len(s) : s[i] = s[j] => i = j

Prefix(s, t) == Len(s) <= Len(t) /\ \A i \in 1..Len(s) : t[i] = s[i]

(* A view follows its object, and an object with a view is followed by it *)
Paired(s) ==
  /\ \A i \in 1..Len(s) : s[i] < 0 => i > 1 /\ s[i - 1] = -s[i] /\ s[i] \in {-o : o \in Viewed}
  /\ \A i \in 1..Len(s) : s[i] \in Viewed => i < Len(s) /\ s[i + 1] = -s[i]
  /\ \A i \in 1..Len(s) : s[i] # 0

Inv ==
  /\ TypeOK
  /\ Prefix(path, ancestors)
  /\ Distinct(ancestors)
  /\ Paired(path)
  /\ \A i \in 1..Len(ancestors) : ancestors[i] # 0

LEMMA KeptIsPath ==
  ASSUME Inv
  PROVE  Kept(ancestors, Holder) = path
<1> DEFINE ends == {k \in 0..Len(ancestors) : k = 0 \/ ancestors[k] = Holder}
           end == CHOOSE k \in ends : \A j \in ends : j <= k
<1>1. path \in Seq(Int) /\ ancestors \in Seq(Int) /\ Len(path) \in Nat /\ Len(ancestors) \in Nat
  BY DEF Inv, TypeOK
<1>2. ends = {0, Len(path)}
  <2>1. CASE path = << >>
    <3>1. Holder = 0 /\ Len(path) = 0 BY <2>1 DEF Holder, Root
    <3>2. \A k \in 1..Len(ancestors) : ancestors[k] # 0 BY DEF Inv
    <3> QED BY <1>1, <3>1, <3>2
  <2>2. CASE path # << >>
    <3>1. Len(path) \in 1..Len(path) BY <1>1, <2>2
    <3>2. Holder = path[Len(path)] BY <2>2 DEF Holder
    <3>3. Len(path) \in 1..Len(ancestors) /\ ancestors[Len(path)] = Holder
      BY <1>1, <3>1, <3>2 DEF Inv, Prefix
    <3>4. \A k \in 1..Len(ancestors) : ancestors[k] = Holder => k = Len(path)
      BY <3>3 DEF Inv, Distinct
    <3> QED BY <1>1, <3>3, <3>4
  <2> QED BY <2>1, <2>2
<1>3. end = Len(path)
  BY <1>1, <1>2
<1>4. SubSeq(ancestors, 1, Len(path)) = path
  BY <1>1 DEF Inv, Prefix
<1> QED BY <1>3, <1>4 DEF Kept

LEMMA EntriesOf ==
  ASSUME NEW o \in Objects
  PROVE  /\ Entries(o) \in Seq(Int)
         /\ o \in Int /\ o > 0
         /\ o \in Viewed => Len(Entries(o)) = 2 /\ Entries(o)[1] = o /\ Entries(o)[2] = -o
         /\ o \notin Viewed => Len(Entries(o)) = 1 /\ Entries(o)[1] = o
BY ObjectsAreNumbers DEF Entries

LEMMA VisitKeeps ==
  ASSUME Inv, NEW o \in Objects, Visit(o)
  PROVE  Inv' /\ (path' = path <=> o \in Range(path))
<1>1. Kept(ancestors, Holder) = path BY KeptIsPath
<1>2. path \in Seq(Int) /\ Len(path) \in Nat BY DEF Inv, TypeOK
<1>3. Distinct(path) /\ \A i \in 1..Len(path) : path[i] # 0
  BY <1>2 DEF Inv, Distinct, Prefix, Paired, TypeOK
<1>4. CASE o \in Range(path)
  <2>1. path' = path /\ ancestors' = path BY <1>1, <1>4 DEF Visit
  <2> QED BY <1>2, <1>3, <1>4, <2>1 DEF Inv, TypeOK, Prefix, Distinct, Paired
<1>5. CASE o \notin Range(path)
  <2> DEFINE n == Len(path)
             new == path \o Entries(o)
  <2>1. path' = new /\ ancestors' = new BY <1>1, <1>5 DEF Visit
  <2>2. /\ Entries(o) \in Seq(Int) /\ o \in Int /\ o > 0
        /\ o \in Viewed => Len(Entries(o)) = 2 /\ Entries(o)[1] = o /\ Entries(o)[2] = -o
        /\ o \notin Viewed => Len(Entries(o)) = 1 /\ Entries(o)[1] = o
    BY EntriesOf
  <2>3. new \in Seq(Int) BY <1>2, <2>2
  <2>4. \A i \in 1..n : new[i] = path[i] BY <1>2, <2>2
  <2>5. Len(new) = n + Len(Entries(o)) /\ new[n + 1] = o BY <1>2, <2>2
  <2>6. o \in Viewed => Len(new) = n + 2 /\ new[n + 2] = -o BY <1>2, <2>2
  <2>7. o \notin Viewed => Len(new) = n + 1 BY <2>2, <2>5
  <2>8. \A i \in 1..n : path[i] # o BY <1>2, <1>5 DEF Range
  <2>9. \A i \in 1..n : path[i] # -o
    <3> SUFFICES ASSUME NEW i \in 1..n, path[i] = -o PROVE FALSE OBVIOUS
    <3>1. path[i] < 0 BY <2>2
    <3>2. i > 1 /\ path[i - 1] = -path[i] BY <3>1 DEF Inv, Paired
    <3>3. i - 1 \in 1..n /\ path[i - 1] = o BY <1>2, <2>2, <3>2
    <3> QED BY <2>8, <3>3
  <2>10. Len(new) \in {n + 1, n + 2} BY <2>6, <2>7
  <2> HIDE DEF new
  <2>11. Distinct(new)
    <3> SUFFICES ASSUME NEW i \in 1..Len(new), NEW j \in 1..Len(new), new[i] = new[j] PROVE i = j
      BY DEF Distinct
    <3>1. CASE o \in Viewed
      <4>1. i \in 1..n \/ i = n + 1 \/ i = n + 2 BY <1>2, <2>6, <3>1
      <4>2. j \in 1..n \/ j = n + 1 \/ j = n + 2 BY <1>2, <2>6, <3>1
      <4>3. new[n + 1] # new[n + 2] BY <2>2, <2>5, <2>6, <3>1
      <4> QED BY <1>3, <2>4, <2>5, <2>6, <2>8, <2>9, <3>1, <4>1, <4>2, <4>3 DEF Distinct
    <3>2. CASE o \notin Viewed
      <4>1. i \in 1..n \/ i = n + 1 BY <1>2, <2>7, <3>2
      <4>2. j \in 1..n \/ j = n + 1 BY <1>2, <2>7, <3>2
      <4> QED BY <1>3, <2>4, <2>5, <2>8, <4>1, <4>2 DEF Distinct
    <3> QED BY <3>1, <3>2
  <2>12. Paired(new)
    <3>1. ASSUME NEW i \in 1..n
          PROVE  /\ new[i] < 0 => i > 1 /\ new[i - 1] = -new[i] /\ new[i] \in {-v : v \in Viewed}
                 /\ new[i] \in Viewed => i < Len(new) /\ new[i + 1] = -new[i]
                 /\ new[i] # 0
      <4>1. new[i] = path[i] BY <2>4
      <4>2. ASSUME new[i] < 0 PROVE i > 1 /\ new[i - 1] = -new[i] /\ new[i] \in {-v : v \in Viewed}
        <5>1. i > 1 /\ path[i - 1] = -path[i] /\ path[i] \in {-v : v \in Viewed}
          BY <4>1, <4>2 DEF Inv, Paired
        <5>2. i - 1 \in 1..n BY <1>2, <5>1
        <5> QED BY <2>4, <4>1, <5>1, <5>2
      <4>3. ASSUME new[i] \in Viewed PROVE i < Len(new) /\ new[i + 1] = -new[i]
        <5>1. i < n /\ path[i + 1] = -path[i] BY <4>1, <4>3 DEF Inv, Paired
        <5>2. i + 1 \in 1..n BY <1>2, <5>1
        <5> QED BY <1>2, <2>4, <2>10, <4>1, <5>1, <5>2
      <4>4. new[i] # 0 BY <1>3, <4>1
      <4> QED BY <4>2, <4>3, <4>4
    <3>2. CASE o \in Viewed
      <4>1. \A i \in 1..Len(new) : i \in 1..n \/ i = n + 1 \/ i = n + 2 BY <1>2, <2>6, <3>2
      <4>2. new[n + 1] = o /\ new[n + 2] = -o /\ n + 1 < Len(new) /\ n + 2 > 1 /\ (n + 2) - 1 = n + 1 /\ (n + 1) + 1 = n + 2
        BY <1>2, <2>5, <2>6, <3>2
      <4>3. -o \notin Viewed /\ -(-o) = o /\ ~(o < 0) /\ -o # 0 /\ o # 0
        BY <2>2, ObjectsAreNumbers, ViewedAreObjects
      <4>4. -o \in {-v : v \in Viewed} BY <3>2
      <4> QED BY <3>1, <3>2, <4>1, <4>2, <4>3, <4>4 DEF Paired
    <3>3. CASE o \notin Viewed
      <4>1. \A i \in 1..Len(new) : i \in 1..n \/ i = n + 1 BY <1>2, <2>7, <3>3
      <4>2. new[n + 1] = o /\ ~(o < 0) /\ o # 0 BY <2>2, <2>5
      <4> QED BY <3>1, <3>3, <4>1, <4>2 DEF Paired
    <3> QED BY <3>2, <3>3
  <2>13. Inv'
    <3>1. Prefix(new, new) BY <1>2, <2>10 DEF Prefix
    <3> QED BY <2>1, <2>3, <2>11, <2>12, <3>1 DEF Inv, TypeOK, Paired, Prefix, Distinct
  <2>14. path' # path
    BY <1>2, <2>1, <2>10
  <2> QED BY <1>5, <2>13, <2>14
<1> QED BY <1>4, <1>5

LEMMA LeaveKeeps ==
  ASSUME Inv, Leave
  PROVE  Inv'
<1> DEFINE n == Len(path)
           m == n - (IF Holder < 0 THEN 2 ELSE 1)
<1>1. path \in Seq(Int) /\ n \in Nat /\ n >= 1 /\ Holder = path[n] /\ Holder \in Int
  BY DEF Inv, TypeOK, Leave, Holder
<1>2. Holder < 0 => n > 1 /\ path[n - 1] = -path[n]
  BY <1>1 DEF Inv, Paired
<1>3. m \in Nat /\ m < n BY <1>1, <1>2
<1>4. path' = SubSeq(path, 1, m) /\ ancestors' = ancestors BY DEF Leave
<1> HIDE DEF m
<1>5. path' \in Seq(Int) /\ Len(path') = m /\ \A i \in 1..m : path'[i] = path[i]
  BY <1>1, <1>3, <1>4
<1>6. Prefix(path', ancestors)
  BY <1>1, <1>3, <1>5 DEF Inv, Prefix, TypeOK
<1>7. m \in 1..n => path[m] \notin Viewed
  <2> SUFFICES ASSUME m \in 1..n, path[m] \in Viewed PROVE FALSE OBVIOUS
  <2>1. path[m + 1] = -path[m] /\ path[m] > 0 /\ path[m] \in Int
    BY ViewedAreObjects, ObjectsAreNumbers DEF Inv, Paired
  <2>2. CASE Holder < 0
    <3>1. m = n - 2 BY <2>2 DEF m
    <3>2. path[n - 1] = -path[n] /\ n - 1 = m + 1 BY <1>1, <1>2, <2>2, <3>1
    <3> QED BY <1>1, <2>1, <2>2, <3>2
  <2>3. CASE ~(Holder < 0)
    <3>1. m + 1 = n BY <1>1, <2>3 DEF m
    <3> QED BY <1>1, <2>1, <2>3, <3>1
  <2> QED BY <2>2, <2>3
<1>8. Paired(path')
  <2> SUFFICES ASSUME NEW i \in 1..m
      PROVE  /\ path'[i] < 0 => i > 1 /\ path'[i - 1] = -path'[i] /\ path'[i] \in {-o : o \in Viewed}
             /\ path'[i] \in Viewed => i < m /\ path'[i + 1] = -path'[i]
             /\ path'[i] # 0
    BY <1>5 DEF Paired
  <2>1. i \in 1..n /\ path'[i] = path[i] BY <1>1, <1>3, <1>5
  <2>2. ASSUME path'[i] < 0
        PROVE  i > 1 /\ path'[i - 1] = -path'[i] /\ path'[i] \in {-o : o \in Viewed}
    <3>1. i > 1 /\ path[i - 1] = -path[i] /\ path[i] \in {-o : o \in Viewed}
      BY <2>1, <2>2 DEF Inv, Paired
    <3>2. i - 1 \in 1..m BY <1>3, <3>1
    <3> QED BY <1>5, <2>1, <3>1, <3>2
  <2>3. ASSUME path'[i] \in Viewed PROVE i < m /\ path'[i + 1] = -path'[i]
    <3>1. path[i + 1] = -path[i] BY <2>1, <2>3 DEF Inv, Paired
    <3>2. i # m BY <1>7, <2>1, <2>3
    <3>3. i + 1 \in 1..m BY <1>3, <3>2
    <3> QED BY <1>3, <1>5, <2>1, <3>1, <3>2, <3>3
  <2>4. path'[i] # 0 BY <2>1 DEF Inv, Paired
  <2> QED BY <2>2, <2>3, <2>4
<1> QED BY <1>4, <1>5, <1>6, <1>8 DEF Inv, TypeOK, Distinct

LEMMA InvIsInductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, Prefix, Distinct, Paired
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv' OBVIOUS
  <2>1. ASSUME NEW o \in Objects, Visit(o) PROVE Inv' BY <2>1, VisitKeeps
  <2>2. CASE Leave BY <2>2, LeaveKeeps
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars, Inv, TypeOK, Prefix, Distinct, Paired
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Spec => [](TypeOK /\ PathIsAPrefix /\ NoObjectTwice)
<1>1. Inv => TypeOK /\ PathIsAPrefix /\ NoObjectTwice
  <2> SUFFICES ASSUME Inv PROVE TypeOK /\ PathIsAPrefix /\ NoObjectTwice OBVIOUS
  <2>1. TypeOK /\ PathIsAPrefix BY DEF Inv, Prefix, PathIsAPrefix
  <2>2. NoObjectTwice
    BY DEF Inv, TypeOK, Prefix, Distinct, NoObjectTwice
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, InvIsInductive, PTL

THEOREM Spec => LeavesOutCircles
<1>1. Inv /\ [Next]_vars => [\A o \in Objects : Visit(o) => (path' = path <=> o \in Range(path))]_vars
  BY VisitKeeps
<1> QED BY <1>1, InvIsInductive, PTL DEF Spec, LeavesOutCircles
=============================================================================
