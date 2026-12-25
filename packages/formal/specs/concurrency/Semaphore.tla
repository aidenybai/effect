------------------------------ MODULE Semaphore ------------------------------
(***************************************************************************)
(* effect/Semaphore, for fibers that take one permit each.  held is the    *)
(* set of fibers between a take and its release, taken the counter that    *)
(* the implementation keeps.                                               *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Fibers, Permits

ASSUME PermitsNat == Permits \in Nat

VARIABLES taken, held

vars == <<taken, held>>

Init == taken = 0 /\ held = {}

Take(f) ==
  /\ f \notin held
  /\ taken < Permits
  /\ taken' = taken + 1
  /\ held' = held \cup {f}

Release(f) ==
  /\ f \in held
  /\ taken' = taken - 1
  /\ held' = held \ {f}

Next == \E f \in Fibers : Take(f) \/ Release(f)

Spec == Init /\ [][Next]_vars

TypeOK == taken \in 0..Permits /\ held \in SUBSET Fibers

CountsHolders == IsFiniteSet(held) /\ taken = Cardinality(held)

Inv == TypeOK /\ CountsHolders

NeverOverdrawn == Cardinality(held) <= Permits
=============================================================================
