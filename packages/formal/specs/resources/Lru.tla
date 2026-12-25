-------------------------------- MODULE Lru --------------------------------
(***************************************************************************)
(* Which entries effect/Cache and effect/ScopedCache keep.  last[k] is the *)
(* time key k was last read or set, and 0 when it never was or when it was *)
(* invalidated.  A key that comes in when the cache is full takes the      *)
(* place of the one that was used least recently.                          *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Keys, Capacity

ASSUME CapacityType == Capacity \in Nat /\ Capacity > 0

VARIABLES present, last, clock

vars == <<present, last, clock>>

Init ==
  /\ present = {}
  /\ last = [k \in Keys |-> 0]
  /\ clock = 0

IsOldest(k) == \A j \in present : last[k] <= last[j]

Use(k) ==
  /\ clock' = clock + 1
  /\ last' = [last EXCEPT ![k] = clock + 1]
  /\ IF k \in present
     THEN UNCHANGED present
     ELSE IF Cardinality(present) < Capacity
     THEN present' = present \cup {k}
     ELSE \E old \in present : IsOldest(old) /\ present' = (present \ {old}) \cup {k}

Invalidate(k) ==
  /\ present' = present \ {k}
  /\ last' = [last EXCEPT ![k] = 0]
  /\ UNCHANGED clock

Next == \E k \in Keys : Use(k) \/ Invalidate(k)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ present \in SUBSET Keys
  /\ last \in [Keys -> Nat]
  /\ clock \in Nat

Bounded == IsFiniteSet(present) /\ Cardinality(present) <= Capacity

(* What is in the cache was used more recently than anything it dropped. *)
KeepsTheMostRecent ==
  \A k \in Keys \ present, j \in present : last[k] < last[j]

Clock == \A k \in Keys : last[k] <= clock

Distinct == \A j, k \in present : last[j] = last[k] => j = k

Used == \A j \in present : last[j] > 0

Inv == TypeOK /\ Bounded /\ KeepsTheMostRecent /\ Clock /\ Distinct /\ Used

(* Nothing leaves a cache that has room. *)
EvictsOnlyWhenFull ==
  [][\A k \in present \ present' : last'[k] = 0 \/ Cardinality(present) = Capacity]_vars

Bound == clock < 7
=============================================================================
