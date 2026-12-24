------------------------------ MODULE Migrator -------------------------------
(* Several programs migrate one database at once. Each knows the migrations  *)
(* up to its own version. It reads the latest one in a transaction, inserts  *)
(* the rows of those that are missing, runs them and commits. The key of the *)
(* table lets one of them hold a row: an insert waits for the transaction    *)
(* that has the row, and fails if the row is there.                          *)
EXTENDS Integers, Sequences

CONSTANTS Program, Version

ASSUME Types == Version \in [Program -> Nat]

VARIABLES
  latest,    \* the last migration in the table
  log,       \* the migrations that ran in transactions that committed
  phase,
  snapshot   \* the last migration that a program read

vars == <<latest, log, phase, snapshot>>

Phases == {"start", "read", "holds", "done", "locked", "failed"}

IsNew(p) == snapshot[p] < Version[p]
Upto(n) == [i \in 1..n |-> i]

Init ==
  /\ latest = 0
  /\ log = <<>>
  /\ phase = [p \in Program |-> "start"]
  /\ snapshot = [p \in Program |-> 0]

Read(p) ==
  /\ phase[p] = "start"
  /\ phase' = [phase EXCEPT ![p] = "read"]
  /\ snapshot' = [snapshot EXCEPT ![p] = latest]
  /\ UNCHANGED <<latest, log>>

(* Two programs with new migrations that read the same table need the same  *)
(* first row.                                                                *)
Holds(q, row) == phase[q] = "holds" /\ row \in snapshot[q] + 1..Version[q]

Insert(p) ==
  /\ phase[p] = "read"
  /\ IsNew(p)
  /\ \A q \in Program, row \in snapshot[p] + 1..Version[p]: ~Holds(q, row)
  /\ phase' = [phase EXCEPT ![p] = IF snapshot[p] < latest THEN "locked" ELSE "holds"]
  /\ UNCHANGED <<latest, log, snapshot>>

Skip(p) ==
  /\ phase[p] = "read"
  /\ ~IsNew(p)
  /\ phase' = [phase EXCEPT ![p] = "done"]
  /\ UNCHANGED <<latest, log, snapshot>>

Commit(p) ==
  /\ phase[p] = "holds"
  /\ phase' = [phase EXCEPT ![p] = "done"]
  /\ latest' = Version[p]
  /\ log' = log \o [i \in 1..Version[p] - snapshot[p] |-> snapshot[p] + i]
  /\ UNCHANGED snapshot

(* A migration fails, or the program is interrupted. *)
Rollback(p) ==
  /\ phase[p] \in {"start", "read", "holds"}
  /\ phase' = [phase EXCEPT ![p] = "failed"]
  /\ UNCHANGED <<latest, log, snapshot>>

Step(p) == Read(p) \/ Insert(p) \/ Skip(p) \/ Commit(p)

Next == \E p \in Program: Step(p) \/ Rollback(p)

Spec == Init /\ [][Next]_vars /\ WF_vars(\E p \in Program: Step(p))
-----------------------------------------------------------------------------
TypeOK ==
  /\ latest \in Nat
  /\ log \in Seq(Nat)
  /\ phase \in [Program -> Phases]
  /\ snapshot \in [Program -> Nat]

(* Every migration ran once, and in order. *)
OnceInOrder == log = Upto(latest)

OneAtATime == \A p, q \in Program: phase[p] = "holds" /\ phase[q] = "holds" => p = q

HoldersAreFresh == \A p \in Program: phase[p] = "holds" => snapshot[p] = latest /\ IsNew(p)
NoneFromTheFuture == \A p \in Program: snapshot[p] <= latest

Inv == TypeOK /\ OnceInOrder /\ OneAtATime /\ HoldersAreFresh /\ NoneFromTheFuture

(* A program that is done has the tables that it needs. *)
DoneIsMigrated == \A p \in Program: phase[p] = "done" => Version[p] <= latest

IsOver == \A p \in Program: phase[p] \in {"done", "locked", "failed"}
Terminates == <>IsOver

(* For the model: one old program and two new ones. *)
OldAndNew == [p \in Program |-> IF p = 1 THEN 1 ELSE 3]
=============================================================================
