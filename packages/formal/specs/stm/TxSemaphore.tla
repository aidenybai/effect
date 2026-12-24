------------------------------ MODULE TxSemaphore ------------------------------
(***************************************************************************)
(* TxSemaphore, for fibers that take one permit each.  An acquire is a     *)
(* transaction, so it is one step.  permits is the counter that the        *)
(* implementation keeps, holders the fibers between an acquire and its     *)
(* release.                                                                *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Fibers, Capacity

ASSUME CapacityNat == Capacity \in Nat

VARIABLES permits, holders

vars == <<permits, holders>>

Init == permits = Capacity /\ holders = {}

Acquire(f) ==
  /\ f \notin holders
  /\ permits > 0
  /\ permits' = permits - 1
  /\ holders' = holders \cup {f}

Release(f) ==
  /\ f \in holders
  /\ permits' = permits + 1
  /\ holders' = holders \ {f}

Next == \E f \in Fibers : Acquire(f) \/ Release(f)

Spec == Init /\ [][Next]_vars

TypeOK == permits \in 0..Capacity /\ holders \in SUBSET Fibers

CountsHolders == IsFiniteSet(holders) /\ permits + Cardinality(holders) = Capacity

Inv == TypeOK /\ CountsHolders

NeverOverdrawn == Cardinality(holders) <= Capacity

(* Once nobody holds a permit, every permit is back. *)
ReturnsAll == holders = {} => permits = Capacity
=============================================================================
