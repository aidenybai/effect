------------------------------ MODULE PoolWake ------------------------------
(***************************************************************************)
(* How a borrower of effect/Pool that found no free slot gets one later.   *)
(* It falls asleep.  Whoever returns a slot while somebody is asleep       *)
(* schedules one wake, a task that gives a free slot to a sleeper if both  *)
(* are still there when it runs.  A borrower that comes while others sleep *)
(* queues behind them, even beside a free slot.                            *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Users, Capacity

ASSUME CapacityType == Capacity \in Nat

VARIABLES asleep, using, done, free, wakes

vars == <<asleep, using, done, free, wakes>>

Init ==
  /\ asleep = {}
  /\ using = {}
  /\ done = {}
  /\ free = Capacity
  /\ wakes = 0

Known == asleep \cup using \cup done

Borrow(u) ==
  /\ u \notin Known
  /\ IF free > 0 /\ asleep = {}
     THEN using' = using \cup {u} /\ free' = free - 1 /\ UNCHANGED asleep
     ELSE asleep' = asleep \cup {u} /\ UNCHANGED <<using, free>>
  /\ UNCHANGED <<done, wakes>>

(* The end of a use, also when it is interrupted. *)
Return(u) ==
  /\ u \in using
  /\ using' = using \ {u}
  /\ done' = done \cup {u}
  /\ free' = free + 1
  /\ wakes' = IF asleep = {} THEN wakes ELSE wakes + 1
  /\ UNCHANGED asleep

Leave(u) ==
  /\ u \in asleep
  /\ asleep' = asleep \ {u}
  /\ done' = done \cup {u}
  /\ UNCHANGED <<using, free, wakes>>

Wake ==
  /\ wakes > 0
  /\ wakes' = wakes - 1
  /\ IF free > 0 /\ asleep # {}
     THEN \E u \in asleep :
            /\ asleep' = asleep \ {u}
            /\ using' = using \cup {u}
            /\ free' = free - 1
     ELSE UNCHANGED <<asleep, using, free>>
  /\ UNCHANGED done

Next == Wake \/ \E u \in Users : Borrow(u) \/ Return(u) \/ Leave(u)

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(Wake) /\ \A u \in Users : WF_vars(Return(u))

TypeOK ==
  /\ asleep \in SUBSET Users
  /\ using \in SUBSET Users
  /\ done \in SUBSET Users
  /\ free \in 0..Capacity
  /\ wakes \in Nat

(* No wake is lost: while somebody sleeps, one is pending for each free slot. *)
EveryFreeSlotHasAWake == asleep # {} => wakes >= free

EverySlotIsCounted == IsFiniteSet(using) /\ free + Cardinality(using) = Capacity

(* Nobody sleeps while nothing is left that could wake them. *)
NobodyIsStranded == asleep # {} /\ Capacity > 0 => wakes > 0 \/ using # {}

Disjoint ==
  /\ asleep \cap using = {}
  /\ asleep \cap done = {}
  /\ using \cap done = {}

Inv == TypeOK /\ EveryFreeSlotHasAWake /\ EverySlotIsCounted /\ Disjoint

EverybodyIsServed == \A u \in Users : u \in asleep ~> u \notin asleep
=============================================================================
