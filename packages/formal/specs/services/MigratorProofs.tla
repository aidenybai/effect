--------------------------- MODULE MigratorProofs ----------------------------
EXTENDS Migrator, SequenceTheorems, TLAPS

LEMMA Extend ==
  ASSUME NEW m \in Nat, NEW n \in Nat, m <= n
  PROVE  Upto(m) \o [i \in 1..n - m |-> m + i] = Upto(n)
<1> DEFINE more == [i \in 1..n - m |-> m + i]
<1>1. Upto(m) \in Seq(Nat) /\ more \in Seq(Nat) /\ Upto(n) \in Seq(Nat)
  BY DEF Upto
<1>2. Len(Upto(m)) = m /\ Len(more) = n - m /\ Len(Upto(n)) = n
  BY DEF Upto
<1>3. Upto(m) \o more \in Seq(Nat) /\ Len(Upto(m) \o more) = n
  BY <1>1, <1>2
<1>4. ASSUME NEW i \in 1..n PROVE (Upto(m) \o more)[i] = Upto(n)[i]
  <2>1. CASE i <= m
    BY <1>1, <1>2, <2>1 DEF Upto
  <2>2. CASE i > m
    BY <1>1, <1>2, <2>2 DEF Upto
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, <1>4

THEOREM Invariance == Spec => []Inv
<1>1. Init => Inv
  BY Types DEF Init, Inv, TypeOK, Phases, OnceInOrder, Upto, OneAtATime, HoldersAreFresh, NoneFromTheFuture
<1>2. ASSUME Inv, [Next]_vars PROVE Inv'
  <2> USE Types
  <2>1. ASSUME NEW p \in Program, Read(p) PROVE Inv'
    BY <1>2, <2>1 DEF Read, Inv, TypeOK, Phases, OnceInOrder, Upto, OneAtATime, HoldersAreFresh, NoneFromTheFuture, IsNew
  <2>2. ASSUME NEW p \in Program, Insert(p) PROVE Inv'
    <3> USE DEF Inv, TypeOK
    <3>1. snapshot' = snapshot /\ latest' = latest /\ log' = log /\ phase' \in [Program -> Phases]
      BY <1>2, <2>2 DEF Insert, Phases
    <3>2. ASSUME phase'[p] = "holds"
          PROVE  snapshot[p] = latest /\ IsNew(p) /\ \A q \in Program: phase[q] # "holds"
      <4>1. ~(snapshot[p] < latest) /\ IsNew(p)
        BY <1>2, <2>2, <3>2 DEF Insert
      <4>2. snapshot[p] = latest
        BY <1>2, <4>1 DEF NoneFromTheFuture
      <4>3. ASSUME NEW q \in Program, phase[q] = "holds" PROVE FALSE
        <5>1. snapshot[q] = latest /\ latest < Version[q]
          BY <1>2, <4>3 DEF HoldersAreFresh, IsNew
        <5>2. latest + 1 \in snapshot[p] + 1..Version[p] /\ latest + 1 \in snapshot[q] + 1..Version[q]
          BY <1>2, <4>1, <4>2, <5>1 DEF IsNew
        <5> QED BY <2>2, <4>3, <5>2 DEF Insert, Holds
      <4> QED BY <4>1, <4>2, <4>3
    <3>3. OneAtATime' /\ HoldersAreFresh'
      BY <1>2, <2>2, <3>1, <3>2 DEF Insert, OneAtATime, HoldersAreFresh, IsNew
    <3> QED BY <1>2, <3>1, <3>3 DEF OnceInOrder, NoneFromTheFuture, Upto
  <2>3. ASSUME NEW p \in Program, Skip(p) PROVE Inv'
    BY <1>2, <2>3 DEF Skip, Inv, TypeOK, Phases, OnceInOrder, Upto, OneAtATime, HoldersAreFresh, NoneFromTheFuture, IsNew
  <2>4. ASSUME NEW p \in Program, Commit(p) PROVE Inv'
    <3> USE DEF Inv, TypeOK
    <3>1. snapshot[p] = latest /\ latest < Version[p] /\ latest' = Version[p]
      BY <1>2, <2>4 DEF Commit, HoldersAreFresh, IsNew
    <3>2. log' = Upto(latest)' /\ log' \in Seq(Nat)
      <4>1. log' = Upto(Version[p])
        BY <1>2, <2>4, <3>1, Extend DEF Commit, OnceInOrder
      <4>2. Upto(latest)' = Upto(Version[p])
        BY <3>1 DEF Upto
      <4>3. Upto(Version[p]) \in Seq(Nat)
        BY DEF Upto
      <4> QED BY <4>1, <4>2, <4>3
    <3>3. \A q \in Program: phase'[q] # "holds"
      BY <1>2, <2>4 DEF Commit, OneAtATime
    <3> QED BY <1>2, <2>4, <3>1, <3>2, <3>3
         DEF Commit, Phases, OnceInOrder, OneAtATime, HoldersAreFresh, NoneFromTheFuture
  <2>5. ASSUME NEW p \in Program, Rollback(p) PROVE Inv'
    BY <1>2, <2>5 DEF Rollback, Inv, TypeOK, Phases, OnceInOrder, Upto, OneAtATime, HoldersAreFresh, NoneFromTheFuture, IsNew
  <2>6. CASE UNCHANGED vars
    BY <1>2, <2>6 DEF vars, Inv, TypeOK, OnceInOrder, Upto, OneAtATime, HoldersAreFresh, NoneFromTheFuture, IsNew
  <2> QED BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next, Step
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Migrated == Spec => []DoneIsMigrated
<1>1. Init => DoneIsMigrated
  BY DEF Init, DoneIsMigrated
<1>2. Inv /\ DoneIsMigrated /\ [Next]_vars => DoneIsMigrated'
  <2> SUFFICES ASSUME Inv, DoneIsMigrated, [Next]_vars, NEW q \in Program, phase'[q] = "done"
               PROVE  Version'[q] <= latest'
    BY DEF DoneIsMigrated
  <2> USE Types DEF Inv, TypeOK
  <2>1. latest <= latest' /\ latest' \in Nat
    BY DEF Next, Step, Read, Insert, Skip, Commit, Rollback, vars, HoldersAreFresh, IsNew
  <2>2. CASE phase[q] = "done"
    BY <2>1, <2>2 DEF DoneIsMigrated
  <2>3. CASE phase[q] # "done"
    <3>1. Skip(q) \/ Commit(q)
      BY <2>3 DEF Next, Step, Read, Insert, Skip, Commit, Rollback, vars, Phases
    <3> QED BY <2>1, <3>1 DEF Skip, Commit, IsNew, NoneFromTheFuture
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2, Invariance, PTL DEF Spec
=============================================================================
