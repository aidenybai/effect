------------------------------ MODULE Snowflake ------------------------------
(***************************************************************************)
(* The generator of effect/cluster/Snowflake for one machine id. The clock *)
(* may stand still or go backwards.                                        *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS PerMillisecond, Machines

ASSUME Types == PerMillisecond \in Nat /\ PerMillisecond >= 1 /\ Machines \in Nat /\ Machines >= 1

VARIABLES at, sequence, last

vars == <<at, sequence, last>>

Id(time, machine, number) == (time * Machines + machine) * PerMillisecond + number

(* last is the pair of the newest id, and -1 when there is none. *)
Init ==
  /\ at \in Nat
  /\ sequence = 0
  /\ last = <<-1, 0>>

Generate(now) ==
  LET time == IF now > at THEN now ELSE IF sequence >= PerMillisecond THEN at + 1 ELSE at
      number == IF now > at \/ sequence >= PerMillisecond THEN 0 ELSE sequence
  IN  /\ at' = time
      /\ sequence' = number + 1
      /\ last' = <<time, number>>

Next == \E now \in Nat : Generate(now)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ at \in Nat
  /\ sequence \in 0..PerMillisecond
  /\ last \in (Nat \cup {-1}) \X (0..(PerMillisecond - 1))

Follows ==
  \/ last = <<-1, 0>> /\ sequence = 0
  \/ last[1] = at /\ last[2] = sequence - 1

Inv == TypeOK /\ Follows

Before(p, q) == p[1] < q[1] \/ (p[1] = q[1] /\ p[2] < q[2])

(* Every id is greater than the one before it. *)
Increases == [][Before(last, last')]_vars

===============================================================================
