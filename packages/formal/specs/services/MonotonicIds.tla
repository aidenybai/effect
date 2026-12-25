---------------------------- MODULE MonotonicIds -----------------------------
(* The state of the generators of UUIDv7 and ULID: the last timestamp and a   *)
(* counter. A new millisecond starts at a random count. While the clock       *)
(* stands still or goes back, the counter goes up, and when it is full the    *)
(* timestamp goes up instead.                                                 *)
EXTENDS Integers

CONSTANTS
  MaxTime,   \* the last timestamp
  MaxCount,  \* the last count
  Seeds      \* the counts that a millisecond may start at

ASSUME Limits == MaxTime \in Nat /\ MaxCount \in Nat /\ Seeds \in SUBSET (0..MaxCount)

VARIABLES
  time,   \* of the last ID, or -1
  count

vars == <<time, count>>

Init ==
  /\ time = -1
  /\ count = 0

(* The clock says now, which can be before the last time. *)
Generate(now, seed) ==
  \/ /\ now > time
     /\ time' = now
     /\ count' = seed
  \/ /\ now <= time /\ count < MaxCount
     /\ time' = time
     /\ count' = count + 1
  \/ /\ now <= time /\ count = MaxCount /\ time < MaxTime
     /\ time' = time + 1
     /\ count' = seed

Next == \E now \in 0..MaxTime, seed \in Seeds: Generate(now, seed)

Spec == Init /\ [][Next]_vars
-----------------------------------------------------------------------------
TypeOK ==
  /\ time \in -1..MaxTime
  /\ count \in 0..MaxCount

(* An ID is its timestamp and then its count, which sorts like this number. *)
Number == time * (MaxCount + 1) + count

(* Every ID sorts after the previous one. *)
Increasing == [][Number' > Number]_vars

(* A timestamp is never behind the clock. *)
InTime == [][\A now \in 0..MaxTime, seed \in Seeds: Generate(now, seed) => time' >= now]_vars
=============================================================================
