--------------------------- MODULE TransactionProofs ---------------------------
EXTENDS Transaction, SequenceTheorems, TLAPS

Facts == TypeOK /\ SeesVersions /\ Registered /\ NoLostWakeup

LEMMA TouchedType ==
  ASSUME TypeOK, SeesVersions, NEW f \in Fibers, NEW r \in Refs
  PROVE  /\ Touched(f, r) \in Entry
         /\ Touched(f, r).held
         /\ Touched(f, r).version <= version[r]
         /\ Touched(f, r).version = version[r] => Touched(f, r).seen = store[r]
  BY DEF Touched, TypeOK, SeesVersions, Entry

LEMMA AbsentType == Absent \in Entry /\ ~Absent.held /\ ~Absent.written
  BY InitialValue DEF Absent, Entry

LEMMA CommitStoreType ==
  ASSUME TypeOK, NEW f \in Fibers, Commit(f)
  PROVE  store' \in [Refs -> Values]
<1>1. journal[f] \in [Refs -> Entry]
  BY DEF TypeOK
<1> QED BY <1>1 DEF Commit, TypeOK, Entry

LEMMA InitFacts == Init => Facts
  <1> SUFFICES ASSUME Init PROVE Facts
    OBVIOUS
  <1>1. TypeOK
    BY AbsentType, InitialValue DEF Init, TypeOK, Phases, Empty
  <1>2. SeesVersions /\ Registered /\ NoLostWakeup
    BY AbsentType DEF Init, SeesVersions, Registered, NoLostWakeup, Empty
  <1> QED BY <1>1, <1>2 DEF Facts

LEMMA StepFacts == Facts /\ [Next]_vars => Facts'
<1> SUFFICES ASSUME Facts, [Next]_vars PROVE Facts'
  OBVIOUS
<1> USE DEF Facts
<1>1. ASSUME NEW f \in Fibers, Begin(f) PROVE Facts'
  BY <1>1 DEF Begin, TypeOK, Phases, SeesVersions, Registered, NoLostWakeup
<1>2. ASSUME NEW f \in Fibers, NEW s \in Refs, Read(f, s) PROVE Facts'
  <2>1. TypeOK'
    BY <1>2, TouchedType DEF Read, TypeOK
  <2>2. SeesVersions'
    BY <1>2, TouchedType DEF Read, TypeOK, SeesVersions, Touched
  <2>3. Registered' /\ NoLostWakeup'
    BY <1>2 DEF Read, TypeOK, Registered, NoLostWakeup
  <2> QED BY <2>1, <2>2, <2>3
<1>3. ASSUME NEW f \in Fibers, NEW s \in Refs, NEW v \in Values, Write(f, s, v) PROVE Facts'
  <2> DEFINE entry == [held |-> TRUE, version |-> Touched(f, s).version, seen |-> Touched(f, s).seen,
                       value |-> v, written |-> TRUE]
  <2>0. entry \in Entry
    BY <1>3, TouchedType DEF Entry
  <2>1. TypeOK'
    BY <1>3, <2>0 DEF Write, TypeOK
  <2>2. SeesVersions'
    BY <1>3, TouchedType DEF Write, TypeOK, SeesVersions
  <2>3. Registered' /\ NoLostWakeup'
    BY <1>3 DEF Write, TypeOK, Registered, NoLostWakeup
  <2> QED BY <2>1, <2>2, <2>3
<1>4. ASSUME NEW f \in Fibers, Commit(f) PROVE Facts'
  <2>1. /\ store' \in [Refs -> Values]
        /\ version' \in [Refs -> Nat]
        /\ pending' \in [Refs -> SUBSET Fibers]
        /\ phase' \in [Fibers -> Phases]
        /\ journal' \in [Fibers -> [Refs -> Entry]]
    <3>2. store' \in [Refs -> Values]
      BY <1>4, CommitStoreType
    <3>3. version' \in [Refs -> Nat]
      BY <1>4 DEF Commit, TypeOK
    <3>4. pending' \in [Refs -> SUBSET Fibers]
      BY <1>4 DEF Commit, TypeOK
    <3>5. phase' \in [Fibers -> Phases]
      BY <1>4 DEF Commit, TypeOK, Phases
    <3>6. journal' \in [Fibers -> [Refs -> Entry]]
      BY <1>4, AbsentType DEF Commit, TypeOK, Empty
    <3> QED BY <3>2, <3>3, <3>4, <3>5, <3>6
  <2>2. log' \in Seq([Refs -> Entry]) /\ trace' \in Seq([Refs -> Values])
    BY <1>4, <2>1 DEF Commit, TypeOK
  <2>3. TypeOK'
    BY <2>1, <2>2 DEF TypeOK
  <2>4. ASSUME NEW g \in Fibers, NEW r \in Refs
        PROVE  /\ journal'[g][r].held => journal'[g][r].version <= version'[r]
               /\ journal'[g][r].held /\ journal'[g][r].version = version'[r] => journal'[g][r].seen = store'[r]
               /\ journal'[g][r].written => journal'[g][r].held
    <3>1. CASE g = f
      BY <1>4, <3>1, AbsentType DEF Commit, TypeOK, Empty
    <3>2. CASE g # f
      <4>1. journal'[g][r] = journal[g][r] /\ journal[g][r] \in Entry
        BY <1>4, <3>2 DEF Commit, TypeOK
      <4>2. version[r] \in Nat /\ journal[g][r].version \in Nat
        BY <4>1 DEF TypeOK, Entry
      <4>3. /\ version'[r] = version[r] \/ version'[r] = version[r] + 1
            /\ version'[r] = version[r] => store'[r] = store[r]
        BY <1>4, <4>2 DEF Commit, TypeOK
      <4> QED BY <4>1, <4>2, <4>3 DEF SeesVersions
    <3> QED BY <3>1, <3>2
  <2>5. SeesVersions'
    BY <2>4 DEF SeesVersions
  <2>6. ASSUME NEW g \in Fibers, NEW r \in Refs
        PROVE  /\ g \in pending'[r] => phase'[g] \in {"waiting", "woken"}
               /\ phase'[g] = "waiting" /\ journal'[g][r].held =>
                    g \in pending'[r] /\ journal'[g][r].version = version'[r]
    <3>1. CASE g = f
      BY <1>4, <3>1, AbsentType DEF Commit, TypeOK, Empty, Registered
    <3>2. CASE g # f
      <4>1. journal'[g][r] = journal[g][r]
        BY <1>4, <3>2 DEF Commit, TypeOK
      <4>2. phase'[g] = IF phase[g] = "waiting" /\ \E q \in Written(f) : g \in pending[q] THEN "woken" ELSE phase[g]
        BY <1>4, <3>2 DEF Commit, TypeOK
      <4>3. pending'[r] = IF journal[f][r].written THEN {} ELSE pending[r]
        BY <1>4 DEF Commit
      <4>4. ~journal[f][r].written => version'[r] = version[r]
        BY <1>4 DEF Commit
      <4> QED BY <4>1, <4>2, <4>3, <4>4 DEF Registered, NoLostWakeup, Written
    <3> QED BY <3>1, <3>2
  <2>7. Registered' /\ NoLostWakeup'
    BY <2>6 DEF Registered, NoLostWakeup
  <2> QED BY <2>3, <2>5, <2>7
<1>5. ASSUME NEW f \in Fibers, Conflict(f) PROVE Facts'
  BY <1>5, AbsentType DEF Conflict, TypeOK, Empty, SeesVersions, Registered, NoLostWakeup
<1>6. ASSUME NEW f \in Fibers, Fail(f) PROVE Facts'
  BY <1>6, AbsentType DEF Fail, TypeOK, Phases, Empty, SeesVersions, Registered, NoLostWakeup
<1>7. ASSUME NEW f \in Fibers, Retry(f) PROVE Facts'
  BY <1>7 DEF Retry, TypeOK, Phases, SeesVersions, Registered, NoLostWakeup, Consistent
<1>8. ASSUME NEW f \in Fibers, Wake(f) PROVE Facts'
  BY <1>8, AbsentType DEF Wake, TypeOK, Phases, Empty, SeesVersions, Registered, NoLostWakeup
<1>9. ASSUME NEW f \in Fibers, Interrupt(f) PROVE Facts'
  BY <1>9, AbsentType DEF Interrupt, TypeOK, Phases, Empty, SeesVersions, Registered, NoLostWakeup
<1>10. CASE UNCHANGED vars
  BY <1>10 DEF vars, TypeOK, SeesVersions, Registered, NoLostWakeup
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10 DEF Next, Step

LEMMA InitSerializable == Init => Serializable
  BY InitialValue DEF Init, Serializable

(* The step that matters: a commit appends one transaction to the serial  *)
(* history.  Its versions are current, so by SeesVersions it has seen the  *)
(* store that it commits to.                                               *)
LEMMA CommitSerializable ==
  ASSUME Facts, Serializable, NEW f \in Fibers, Commit(f)
  PROVE  Serializable'
<1> DEFINE n == Len(log)
<1>1. /\ log \in Seq([Refs -> Entry]) /\ trace \in Seq([Refs -> Values])
      /\ n \in Nat /\ Len(trace) = n + 1 /\ journal[f] \in [Refs -> Entry]
      /\ store' \in [Refs -> Values]
  BY CommitStoreType DEF Facts, TypeOK, Serializable
<1>2. /\ log' = Append(log, journal[f]) /\ trace' = Append(trace, store')
  BY DEF Commit
<1>3. /\ Len(log') = n + 1 /\ log'[n + 1] = journal[f]
      /\ \A i \in 1..n : log'[i] = log[i]
  BY <1>1, <1>2
<1>4. /\ Len(trace') = n + 2 /\ trace'[n + 2] = store'
      /\ \A i \in 1..(n + 1) : trace'[i] = trace[i]
  BY <1>1, <1>2
<1>5. trace[n + 1] = store
  BY <1>1 DEF Serializable
<1>6. \A r \in Refs : journal[f][r].held => journal[f][r].seen = store[r]
  BY DEF Commit, Consistent, Facts, SeesVersions
<1>7. ASSUME NEW i \in 1..(n + 1), NEW r \in Refs
      PROVE  /\ log'[i][r].held => log'[i][r].seen = trace'[i][r]
             /\ trace'[i + 1][r] = IF log'[i][r].written THEN log'[i][r].value ELSE trace'[i][r]
  <2>1. CASE i = n + 1
    <3>1. trace'[i] = store /\ trace'[i + 1] = store' /\ log'[i] = journal[f]
      BY <2>1, <1>1, <1>3, <1>4, <1>5
    <3>2. store'[r] = IF journal[f][r].written THEN journal[f][r].value ELSE store[r]
      BY DEF Commit
    <3> QED BY <3>1, <3>2, <1>6
  <2>2. CASE i \in 1..n
    <3>1. i \in 1..(n + 1) /\ i + 1 \in 1..(n + 1)
      BY <2>2, <1>1
    <3>2. trace'[i] = trace[i] /\ trace'[i + 1] = trace[i + 1] /\ log'[i] = log[i]
      BY <2>2, <3>1, <1>3, <1>4
    <3> QED BY <2>2, <3>2 DEF Serializable
  <2> QED BY <2>1, <2>2, <1>1
<1>8. trace'[1] = [r \in Refs |-> Initial]
  BY <1>1, <1>4 DEF Serializable
<1> QED
  BY <1>1, <1>3, <1>4, <1>7, <1>8 DEF Serializable

LEMMA StepSerializable == Facts /\ Serializable /\ [Next]_vars => Serializable'
<1> SUFFICES ASSUME Facts, Serializable, [Next]_vars PROVE Serializable'
  OBVIOUS
<1>1. CASE \E f \in Fibers : Commit(f)
  BY <1>1, CommitSerializable
<1>2. CASE UNCHANGED <<store, log, trace>>
  BY <1>2 DEF Serializable
<1> QED
  BY <1>1, <1>2 DEF Next, Step, vars, Begin, Read, Write, Conflict, Fail, Retry, Wake, Interrupt

THEOREM Inductive == Spec => []Inv
<1>1. Init => Facts /\ Serializable
  BY InitFacts, InitSerializable
<1>2. Facts /\ Serializable /\ [Next]_vars => (Facts /\ Serializable)'
  BY StepFacts, StepSerializable
<1>3. Facts /\ Serializable => Inv
  BY DEF Facts, Inv
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec

(* Every committed history is a serial one, for any number of fibers and   *)
(* refs, any bodies, and any schedule.                                     *)
THEOREM Serializability == Spec => []Serializable
  BY Inductive, PTL DEF Inv

THEOREM Atomicity == Spec => OnlyCommitsWrite
<1>1. TypeOK /\ [Next]_vars => [store' # store => \E f \in Fibers : phase'[f] = "committed" /\ phase[f] = "running"]_vars
  BY DEF Next, Step, vars, TypeOK, Begin, Read, Write, Commit, Conflict, Fail, Retry, Wake, Interrupt
<1> QED BY <1>1, Inductive, PTL DEF Spec, OnlyCommitsWrite, Inv

THEOREM SleepsUntilWrite == Spec => WakesOnWrite
<1>1. TypeOK /\ [Next]_vars =>
        [\A f \in Fibers : phase[f] = "waiting" /\ phase'[f] = "woken" =>
           \E g \in Fibers, r \in Refs : journal[g][r].written /\ f \in pending[r]]_vars
  <2> SUFFICES ASSUME TypeOK, [Next]_vars, NEW f \in Fibers, phase[f] = "waiting", phase'[f] = "woken"
               PROVE  \E g \in Fibers, r \in Refs : journal[g][r].written /\ f \in pending[r]
    OBVIOUS
  <2>1. \E g \in Fibers : Commit(g)
    BY DEF Next, Step, vars, TypeOK, Begin, Read, Write, Conflict, Fail, Retry, Wake, Interrupt
  <2> QED BY <2>1 DEF Commit, Written, TypeOK
<1> QED BY <1>1, Inductive, PTL DEF Spec, WakesOnWrite, Inv

(* A woken transaction runs again, if the scheduler runs its tasks. *)
THEOREM Progress == FairSpec => WakesUp
<1> SUFFICES ASSUME NEW f, f \in Fibers PROVE FairSpec => (Woken(f) ~> ~Woken(f))
  BY DEF WakesUp
<1>1. TypeOK /\ Woken(f) => ENABLED <<Wake(f)>>_vars
  <2>1. TypeOK /\ Woken(f) /\ Wake(f) => vars' # vars
    BY DEF Woken, Wake, TypeOK, vars
  <2> QED BY <2>1, ExpandENABLED DEF Woken, Wake, vars, TypeOK
<1>2. TypeOK /\ Woken(f) /\ <<Wake(f)>>_vars => ~Woken(f)'
  BY DEF Woken, Wake, TypeOK
<1>3. FairSpec => WF_vars(Wake(f))
  BY DEF FairSpec
<1>4. FairSpec => []TypeOK
  BY Inductive, PTL DEF FairSpec, Inv
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL
=============================================================================
