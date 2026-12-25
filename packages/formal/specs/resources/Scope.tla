------------------------------- MODULE Scope -------------------------------
(***************************************************************************)
(* effect/Scope.  at[f] is the time a finalizer joined the open scope, or  *)
(* 0.  A closing scope runs its finalizers one at a time, last registered  *)
(* first, or all at once when it is parallel.  A finalizer that joins a    *)
(* closed scope (late) runs at once.  running are the finalizers that have *)
(* started, done the ones that have ended.                                 *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Finalizers, Parallel

ASSUME ParallelType == Parallel \in BOOLEAN

VARIABLES open, clock, at, late, running, done

vars == <<open, clock, at, late, running, done>>

Registered == {f \in Finalizers : at[f] > 0}

Pending == Registered \ (running \cup done)

(* What a scope starts when the finalizers in S are left. *)
Starts(S, r) ==
  \/ S = {} /\ r = {}
  \/ Parallel /\ r = S
  \/ ~Parallel /\ \E f \in S : (\A g \in S : at[g] <= at[f]) /\ r = {f}

Init ==
  /\ open = TRUE
  /\ clock = 0
  /\ at = [f \in Finalizers |-> 0]
  /\ late = {}
  /\ running = {}
  /\ done = {}

Add(f) ==
  /\ open
  /\ at[f] = 0
  /\ clock' = clock + 1
  /\ at' = [at EXCEPT ![f] = clock + 1]
  /\ UNCHANGED <<open, late, running, done>>

AddLate(f) ==
  /\ ~open
  /\ at[f] = 0
  /\ f \notin late
  /\ late' = late \cup {f}
  /\ running' = running \cup {f}
  /\ UNCHANGED <<open, clock, at, done>>

Close ==
  /\ open
  /\ open' = FALSE
  /\ \E r \in SUBSET Registered : Starts(Registered, r) /\ running' = r
  /\ UNCHANGED <<clock, at, late, done>>

Finish(f) ==
  /\ f \in running
  /\ done' = done \cup {f}
  /\ IF f \in late \/ Parallel
     THEN running' = running \ {f}
     ELSE \E r \in SUBSET Pending :
            Starts(Pending, r) /\ running' = (running \ {f}) \cup r
  /\ UNCHANGED <<open, clock, at, late>>

Next == Close \/ \E f \in Finalizers : Add(f) \/ AddLate(f) \/ Finish(f)

Fairness == WF_vars(\E f \in Finalizers : Finish(f))

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ Fairness

TypeOK ==
  /\ open \in BOOLEAN
  /\ clock \in Nat
  /\ at \in [Finalizers -> Nat]
  /\ late \in SUBSET Finalizers
  /\ running \in SUBSET Finalizers
  /\ done \in SUBSET Finalizers

(* A finalizer runs only once the scope is closed. *)
OnlyAfterClose == open => running = {} /\ done = {} /\ late = {}

NeverTwice == running \cap done = {}

(* A sequential scope starts a finalizer only when all later ones have ended. *)
ReverseOrder ==
  ~Parallel =>
    \A f, g \in Registered : at[f] < at[g] /\ f \in running \cup done => g \in done

(* A closed scope has one of its finalizers running until none is left. *)
NothingForgotten == ~open /\ Pending # {} => ~Parallel /\ running \ late # {}

Stamps ==
  /\ \A f \in Finalizers : at[f] <= clock
  /\ \A f, g \in Registered : at[f] = at[g] => f = g
  /\ late \cap Registered = {}
  /\ late \subseteq running \cup done
  /\ running \cup done \subseteq Registered \cup late

Inv ==
  /\ TypeOK
  /\ Stamps
  /\ OnlyAfterClose
  /\ NeverTwice
  /\ ReverseOrder
  /\ NothingForgotten

EverythingRuns == ~open ~> Registered \subseteq done
=============================================================================
