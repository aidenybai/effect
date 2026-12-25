---------------------------- MODULE TxReentrantLock ----------------------------
(***************************************************************************)
(* TxReentrantLock.  reads counts the read locks of each fiber, writer is  *)
(* the fiber that has the write lock and writes how often it took it.      *)
(* Depth bounds how deep one fiber nests its locks.                        *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Fibers, Free, Depth

ASSUME FreeIsNoFiber == Free \notin Fibers
ASSUME DepthNat == Depth \in Nat

VARIABLES reads, writer, writes

vars == <<reads, writer, writes>>

Init ==
  /\ reads = [f \in Fibers |-> 0]
  /\ writer = Free
  /\ writes = 0

AcquireRead(f) ==
  /\ writer \in {Free, f}
  /\ reads[f] < Depth
  /\ reads' = [reads EXCEPT ![f] = @ + 1]
  /\ UNCHANGED <<writer, writes>>

ReleaseRead(f) ==
  /\ reads[f] > 0
  /\ reads' = [reads EXCEPT ![f] = @ - 1]
  /\ UNCHANGED <<writer, writes>>

(* A fiber that is the only reader can upgrade. *)
AcquireWrite(f) ==
  /\ writer \in {Free, f}
  /\ \A g \in Fibers \ {f} : reads[g] = 0
  /\ writes < Depth
  /\ writer' = f
  /\ writes' = writes + 1
  /\ UNCHANGED reads

ReleaseWrite(f) ==
  /\ writer = f
  /\ writes' = writes - 1
  /\ writer' = IF writes = 1 THEN Free ELSE f
  /\ UNCHANGED reads

Next == \E f \in Fibers : AcquireRead(f) \/ ReleaseRead(f) \/ AcquireWrite(f) \/ ReleaseWrite(f)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ reads \in [Fibers -> 0..Depth]
  /\ writer \in Fibers \cup {Free}
  /\ writes \in 0..Depth

(* While a fiber writes, no other fiber reads or writes. *)
Exclusion == \A f, g \in Fibers : writer = f /\ g # f => reads[g] = 0

CountsWrites == writer = Free <=> writes = 0

Inv == TypeOK /\ Exclusion /\ CountsWrites

(* The write lock never passes from one fiber to another without being free. *)
HandsOver == [][writer # Free => writer' \in {writer, Free}]_vars
=============================================================================
