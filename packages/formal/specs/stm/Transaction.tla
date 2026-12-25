------------------------------ MODULE Transaction ------------------------------
(***************************************************************************)
(* The optimistic protocol of Effect.tx.  Each fiber runs one transaction. *)
(* Its body reads and writes refs in any order, and other fibers can step  *)
(* between any two of those operations.  The journal of a fiber records,   *)
(* for each ref that it touched, the version and the value it found, and   *)
(* the value that it wants to leave.  A transaction commits only when      *)
(* every version in its journal is still current.                          *)
(*                                                                         *)
(* log and trace are history: the committed journals in the order of their *)
(* commits, and the store before and after each one.                       *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Fibers, Refs, Values, Initial

ASSUME InitialValue == Initial \in Values

VARIABLES store, version, phase, journal, pending, log, trace

vars == <<store, version, phase, journal, pending, log, trace>>

Phases == {"idle", "running", "waiting", "woken", "committed", "failed", "interrupted"}

Entry == [held: BOOLEAN, version: Nat, seen: Values, value: Values, written: BOOLEAN]

Absent == [held |-> FALSE, version |-> 0, seen |-> Initial, value |-> Initial, written |-> FALSE]

Empty == [r \in Refs |-> Absent]

(* What the journal of f holds for r once f has touched r. *)
Touched(f, r) ==
  IF journal[f][r].held
  THEN journal[f][r]
  ELSE [held |-> TRUE, version |-> version[r], seen |-> store[r], value |-> store[r], written |-> FALSE]

Consistent(f) == \A r \in Refs : journal[f][r].held => journal[f][r].version = version[r]

Written(f) == {r \in Refs : journal[f][r].written}

Init ==
  /\ store = [r \in Refs |-> Initial]
  /\ version = [r \in Refs |-> 0]
  /\ phase = [f \in Fibers |-> "idle"]
  /\ journal = [f \in Fibers |-> Empty]
  /\ pending = [r \in Refs |-> {}]
  /\ log = <<>>
  /\ trace = <<store>>

Begin(f) ==
  /\ phase[f] = "idle"
  /\ phase' = [phase EXCEPT ![f] = "running"]
  /\ UNCHANGED <<store, version, journal, pending, log, trace>>

Read(f, r) ==
  /\ phase[f] = "running"
  /\ journal' = [journal EXCEPT ![f] = [@ EXCEPT ![r] = Touched(f, r)]]
  /\ UNCHANGED <<store, version, phase, pending, log, trace>>

Write(f, r, v) ==
  /\ phase[f] = "running"
  /\ journal' = [journal EXCEPT ![f] = [@ EXCEPT ![r] =
       [held |-> TRUE, version |-> Touched(f, r).version, seen |-> Touched(f, r).seen, value |-> v, written |-> TRUE]]]
  /\ UNCHANGED <<store, version, phase, pending, log, trace>>

(* The fibers that wait for a ref that f writes wake up. *)
Commit(f) ==
  /\ phase[f] = "running"
  /\ Consistent(f)
  /\ store' = [r \in Refs |-> IF journal[f][r].written THEN journal[f][r].value ELSE store[r]]
  /\ version' = [r \in Refs |->
       IF journal[f][r].written /\ journal[f][r].value # store[r] THEN version[r] + 1 ELSE version[r]]
  /\ phase' = [g \in Fibers |->
       IF g = f THEN "committed"
       ELSE IF phase[g] = "waiting" /\ \E r \in Written(f) : g \in pending[r] THEN "woken"
       ELSE phase[g]]
  /\ pending' = [r \in Refs |-> IF journal[f][r].written THEN {} ELSE pending[r]]
  /\ log' = Append(log, journal[f])
  /\ trace' = Append(trace, store')
  /\ journal' = [journal EXCEPT ![f] = Empty]

(* A body that finished or called txRetry on refs that have changed runs again. *)
Conflict(f) ==
  /\ phase[f] = "running"
  /\ ~Consistent(f)
  /\ journal' = [journal EXCEPT ![f] = Empty]
  /\ UNCHANGED <<store, version, phase, pending, log, trace>>

(* A failure rolls back: the journal is dropped. *)
Fail(f) ==
  /\ phase[f] = "running"
  /\ Consistent(f)
  /\ phase' = [phase EXCEPT ![f] = "failed"]
  /\ journal' = [journal EXCEPT ![f] = Empty]
  /\ UNCHANGED <<store, version, pending, log, trace>>

(* txRetry sleeps until one of the refs that it touched is written. *)
Retry(f) ==
  /\ phase[f] = "running"
  /\ Consistent(f)
  /\ phase' = [phase EXCEPT ![f] = "waiting"]
  /\ pending' = [r \in Refs |-> IF journal[f][r].held THEN pending[r] \cup {f} ELSE pending[r]]
  /\ UNCHANGED <<store, version, journal, log, trace>>

Wake(f) ==
  /\ phase[f] = "woken"
  /\ phase' = [phase EXCEPT ![f] = "running"]
  /\ journal' = [journal EXCEPT ![f] = Empty]
  /\ pending' = [r \in Refs |-> pending[r] \ {f}]
  /\ UNCHANGED <<store, version, log, trace>>

Interrupt(f) ==
  /\ phase[f] \in {"running", "waiting", "woken"}
  /\ phase' = [phase EXCEPT ![f] = "interrupted"]
  /\ journal' = [journal EXCEPT ![f] = Empty]
  /\ pending' = [r \in Refs |-> pending[r] \ {f}]
  /\ UNCHANGED <<store, version, log, trace>>

Step(f) ==
  \/ Begin(f)
  \/ \E r \in Refs : Read(f, r)
  \/ \E r \in Refs, v \in Values : Write(f, r, v)
  \/ Commit(f)
  \/ Conflict(f)
  \/ Fail(f)
  \/ Retry(f)
  \/ Wake(f)
  \/ Interrupt(f)

Next == \E f \in Fibers : Step(f)

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ \A f \in Fibers : WF_vars(Wake(f))

-----------------------------------------------------------------------------
TypeOK ==
  /\ store \in [Refs -> Values]
  /\ version \in [Refs -> Nat]
  /\ phase \in [Fibers -> Phases]
  /\ journal \in [Fibers -> [Refs -> Entry]]
  /\ pending \in [Refs -> SUBSET Fibers]
  /\ log \in Seq([Refs -> Entry])
  /\ trace \in Seq([Refs -> Values])

(* A journal entry whose version is current has seen the current value. *)
SeesVersions ==
  \A f \in Fibers, r \in Refs :
    LET entry == journal[f][r] IN
    /\ entry.held => entry.version <= version[r]
    /\ entry.held /\ entry.version = version[r] => entry.seen = store[r]
    /\ entry.written => entry.held

(* pending holds the sleeping fibers, under every ref that they touched. *)
Registered ==
  \A f \in Fibers, r \in Refs :
    /\ f \in pending[r] => phase[f] \in {"waiting", "woken"}
    /\ phase[f] = "waiting" /\ journal[f][r].held => f \in pending[r]

(* While a transaction sleeps, nothing that it read has changed. *)
NoLostWakeup ==
  \A f \in Fibers, r \in Refs :
    phase[f] = "waiting" /\ journal[f][r].held => journal[f][r].version = version[r]

(* The commits have the same effect as running the transactions one at a   *)
(* time: transaction i saw exactly the store that the first i - 1 leave.   *)
Serializable ==
  /\ Len(trace) = Len(log) + 1
  /\ trace[1] = [r \in Refs |-> Initial]
  /\ trace[Len(trace)] = store
  /\ \A i \in 1..Len(log) : \A r \in Refs :
       /\ log[i][r].held => log[i][r].seen = trace[i][r]
       /\ trace[i + 1][r] = IF log[i][r].written THEN log[i][r].value ELSE trace[i][r]

Inv == TypeOK /\ SeesVersions /\ Registered /\ NoLostWakeup /\ Serializable

(* Only a commit changes the store: failures, retries and interrupts don't. *)
OnlyCommitsWrite == [][store' # store => \E f \in Fibers : phase'[f] = "committed" /\ phase[f] = "running"]_vars

(* Nothing but a write to a ref that it read wakes a sleeping transaction. *)
WakesOnWrite ==
  [][\A f \in Fibers : phase[f] = "waiting" /\ phase'[f] = "woken" =>
       \E g \in Fibers, r \in Refs : journal[g][r].written /\ f \in pending[r]]_vars

Woken(f) == phase[f] = "woken"

WakesUp == \A f \in Fibers : Woken(f) ~> ~Woken(f)
=============================================================================
