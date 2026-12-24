---------------------------- MODULE CachedProofs -----------------------------
EXTENDS Cached, TLAPS

USE NothingNotRun
USE DEF Inv, TypeOK, OneRun, RunningIffAwaited, StoredDone, CallersDone, LeavingWaits, CurrentRuns, Waiters

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW c \in Callers, Call(c) PROVE Inv'
    <3>1. CASE current # Nothing
      BY <2>1, <3>1 DEF Call, Join
    <3>2. CASE current = Nothing /\ stored # Nothing
      BY <2>1, <3>2 DEF Call, Join
    <3>3. CASE current = Nothing /\ stored = Nothing
      BY <2>1, <3>3 DEF Call, Join
    <3> QED BY <3>1, <3>2, <3>3
  <2>2. ASSUME NEW c \in Callers, Leave(c) PROVE Inv'
    <3>1. CASE Waiters(joined[c]) = {c}
      BY <2>2, <3>1 DEF Leave
    <3>2. CASE Waiters(joined[c]) # {c}
      BY <2>2, <3>2 DEF Leave
    <3> QED BY <3>1, <3>2
  <2>3. ASSUME NEW r \in Runs, Finish(r) PROVE Inv'
    BY <2>3 DEF Finish
  <2>4. ASSUME NEW r \in Runs, EndAbandoned(r) PROVE Inv'
    BY <2>4 DEF EndAbandoned
  <2>5. CASE Invalidate
    BY <2>5 DEF Invalidate
  <2>6. CASE Expire
    BY <2>6 DEF Expire
  <2>7. CASE UNCHANGED vars
    BY <2>7 DEF vars
  <2>8. ASSUME NEW r \in Runs, InterruptItself(r) PROVE Inv'
    BY <2>8 DEF InterruptItself
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec
=============================================================================
