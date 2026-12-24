------------------------------- MODULE Schedules ------------------------------
(***************************************************************************)
(* The algebra of Schedule.max, Schedule.min and Schedule.recurs.  A       *)
(* schedule is a function from the number of the step to the delay behind  *)
(* it, or to Stop, and it has stopped for good behind its first Stop.      *)
(***************************************************************************)
EXTENDS Integers

Stop == -1

Delays == Nat \cup {Stop}

IsSchedule(f) ==
  /\ f \in [Nat -> Delays]
  /\ \A i, j \in Nat : i <= j /\ f[i] = Stop => f[j] = Stop

(* The delay of both, or no more steps when one has stopped.               *)
Longer(a, b) == IF a = Stop \/ b = Stop THEN Stop ELSE IF a >= b THEN a ELSE b

(* The delay of the ones that still go on.                                 *)
Shorter(a, b) ==
  IF a = Stop THEN b ELSE IF b = Stop THEN a ELSE IF a <= b THEN a ELSE b

Max(f, g) == [i \in Nat |-> Longer(f[i], g[i])]

Min(f, g) == [i \in Nat |-> Shorter(f[i], g[i])]

Recurs(n) == [i \in Nat |-> IF i < n THEN 0 ELSE Stop]

Spaced(d) == [i \in Nat |-> d]

UpTo(f, n) == [i \in Nat |-> IF i < n THEN f[i] ELSE Stop]

(* A finite instance of the lattice, for the model checker.                *)
VARIABLES a, b, c

CONSTANT Highest

Init == a \in (0..Highest) \cup {Stop} /\ b \in (0..Highest) \cup {Stop} /\ c \in (0..Highest) \cup {Stop}

Next == UNCHANGED <<a, b, c>>

Spec == Init /\ [][Next]_<<a, b, c>>

Laws(x, y, z) ==
  /\ Longer(x, x) = x
  /\ Shorter(x, x) = x
  /\ Longer(x, y) = Longer(y, x)
  /\ Shorter(x, y) = Shorter(y, x)
  /\ Longer(x, Longer(y, z)) = Longer(Longer(x, y), z)
  /\ Shorter(x, Shorter(y, z)) = Shorter(Shorter(x, y), z)
  /\ Longer(x, Shorter(x, y)) = x
  /\ Shorter(x, Longer(x, y)) = x
  /\ Longer(x, Shorter(y, z)) = Shorter(Longer(x, y), Longer(x, z))
  /\ Shorter(x, Longer(y, z)) = Longer(Shorter(x, y), Shorter(x, z))

IsLattice == Laws(a, b, c)
===============================================================================
