------------------------ MODULE SqlTransactionProofs -------------------------
EXTENDS SqlTransaction, NaturalsInduction, TLAPS

LEMMA Invariance == Spec => []Inv
<1>1. Init => Inv
  BY DepthType DEF Init, Inv, TypeOK, Copies, Levels, Sees
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DepthType DEF Inv, TypeOK, Copies, Levels, Sees
  <2>1. CASE Begin
    BY <2>1 DEF Begin
  <2>2. CASE Savepoint
    BY <2>2 DEF Savepoint
  <2>3. ASSUME NEW row \in Rows, Write(row) PROVE Inv'
    BY <2>3 DEF Write
  <2>4. CASE RollbackTo
    BY <2>4 DEF RollbackTo
  <2>5. CASE Release
    <3>1. /\ depth - 1 \in Levels /\ depth \in Levels
          /\ saved[depth] = saved[depth - 1] \cup own[depth - 1]
      BY <2>5 DEF Release
    <3>2. TypeOK'
      BY <2>5, <3>1 DEF Release
    <3>3. work' = saved'[depth - 1] \cup own'[depth - 1]
      <4>1. work = saved[depth] \cup own[depth]
        BY <2>5 DEF Release
      <4>2. own'[depth - 1] = own[depth - 1] \cup own[depth] /\ saved'[depth - 1] = saved[depth - 1]
        BY <2>5, <3>1 DEF Release
      <4>3. work' = work /\ depth' = depth - 1
        BY <2>5 DEF Release
      <4> HIDE DEF Inv, TypeOK, Copies, Levels
      <4> QED BY <3>1, <4>1, <4>2, <4>3
    <3>4. \A i \in Levels: i < depth - 1 => own'[i] = own[i] /\ saved'[i] = saved[i]
      BY <2>5 DEF Release
    <3> QED BY <2>5, <3>1, <3>2, <3>3, <3>4 DEF Release
  <2>6. CASE Commit
    BY <2>6 DEF Commit
  <2>7. CASE Rollback
    BY <2>7 DEF Rollback
  <2>8. CASE UNCHANGED vars
    BY <2>8 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Atomic == Spec => AllOrNothing
<1>1. Inv /\ [Next]_vars =>
        [committed' = committed \/ (depth = 1 /\ depth' = 0 /\ committed' = committed \cup own[1])]_vars
  BY DepthType DEF Inv, TypeOK, Copies, Levels, Sees, Next, vars,
    Begin, Savepoint, Write, RollbackTo, Release, Commit, Rollback
<1> QED BY <1>1, Invariance, PTL DEF Spec, AllOrNothing

(* What the levels below keep is part of what the top level started from. *)
LEMMA Below == Inv /\ depth > 0 => \A i \in Levels: i < depth => own[i] \subseteq saved[depth]
<1> SUFFICES ASSUME Inv, depth > 0, NEW i \in Levels, i < depth PROVE own[i] \subseteq saved[depth]
  OBVIOUS
<1> USE DepthType DEF Inv, TypeOK, Copies, Levels, Sees
<1> DEFINE P(n) == i + 1 + n <= depth => own[i] \subseteq saved[i + 1 + n]
<1>1. P(0)
  OBVIOUS
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n + 1)
  <2> SUFFICES ASSUME i + 1 + (n + 1) <= depth PROVE own[i] \subseteq saved[i + 1 + (n + 1)]
    OBVIOUS
  <2> DEFINE j == i + 1 + n
  <2>1. j \in Levels /\ j + 1 \in Levels /\ j < depth /\ j + 1 = i + 1 + (n + 1)
    OBVIOUS
  <2>2. saved[j + 1] = saved[j] \cup own[j]
    BY <2>1
  <2> QED BY <1>2, <2>1, <2>2
<1> HIDE DEF P
<1>3. \A n \in Nat: P(n)
  BY <1>1, <1>2, NatInduction, Isa
<1>4. depth - i - 1 \in Nat /\ i + 1 + (depth - i - 1) = depth
  OBVIOUS
<1> QED BY <1>3, <1>4 DEF P

THEOREM Nested == Spec => NestedRollback
<1>1. Inv /\ [Next]_vars =>
        [RollbackTo => \A i \in Levels: i < depth => own'[i] = own[i] /\ own[i] \subseteq work']_vars
  BY Below DEF Inv, TypeOK, Levels, RollbackTo
<1> QED BY <1>1, Invariance, PTL DEF Spec, NestedRollback

THEOREM Traceless == Spec => NoTrace
<1>1. Inv /\ [Next]_vars => [Rollback => work' = committed /\ committed' = committed]_vars
  BY DEF Inv, Copies, Rollback
<1> QED BY <1>1, Invariance, PTL DEF Spec, NoTrace
=============================================================================
