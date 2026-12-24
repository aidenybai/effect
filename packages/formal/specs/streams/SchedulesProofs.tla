---------------------------- MODULE SchedulesProofs ---------------------------
EXTENDS Schedules, TLAPS

LEMMA Pointwise ==
  ASSUME NEW x \in Delays, NEW y \in Delays, NEW z \in Delays
  PROVE  Laws(x, y, z) /\ Longer(x, y) \in Delays /\ Shorter(x, y) \in Delays
<1> USE DEF Delays, Stop, Longer, Shorter
<1>1. Longer(x, x) = x /\ Shorter(x, x) = x /\ Longer(x, y) \in Delays /\ Shorter(x, y) \in Delays
  OBVIOUS
<1>2. Longer(x, y) = Longer(y, x) /\ Shorter(x, y) = Shorter(y, x)
  OBVIOUS
<1>3. Longer(x, Longer(y, z)) = Longer(Longer(x, y), z)
  OBVIOUS
<1>4. Shorter(x, Shorter(y, z)) = Shorter(Shorter(x, y), z)
  OBVIOUS
<1>5. Longer(x, Shorter(x, y)) = x /\ Shorter(x, Longer(x, y)) = x
  OBVIOUS
<1>6. Longer(x, Shorter(y, z)) = Shorter(Longer(x, y), Longer(x, z))
  OBVIOUS
<1>7. Shorter(x, Longer(y, z)) = Longer(Shorter(x, y), Shorter(x, z))
  OBVIOUS
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Laws

(* `max` and `min` of schedules are schedules: they stop for good, too.    *)
THEOREM Closed ==
  ASSUME NEW f, NEW g, IsSchedule(f), IsSchedule(g)
  PROVE  IsSchedule(Max(f, g)) /\ IsSchedule(Min(f, g))
<1>1. \A i \in Nat : f[i] \in Delays /\ g[i] \in Delays
  BY DEF IsSchedule
<1>2. Max(f, g) \in [Nat -> Delays] /\ Min(f, g) \in [Nat -> Delays]
  BY <1>1, Pointwise DEF Max, Min
<1>3. ASSUME NEW i \in Nat, NEW j \in Nat, i <= j, Max(f, g)[i] = Stop PROVE Max(f, g)[j] = Stop
  <2>1. f[i] = Stop \/ g[i] = Stop
    BY <1>1, <1>3 DEF Max, Longer, Delays, Stop
  <2>2. f[j] = Stop \/ g[j] = Stop
    BY <1>3, <2>1 DEF IsSchedule
  <2> QED BY <2>2 DEF Max, Longer
<1>4. ASSUME NEW i \in Nat, NEW j \in Nat, i <= j, Min(f, g)[i] = Stop PROVE Min(f, g)[j] = Stop
  <2>1. f[i] = Stop /\ g[i] = Stop
    BY <1>1, <1>4 DEF Min, Shorter, Delays, Stop
  <2>2. f[j] = Stop /\ g[j] = Stop
    BY <1>4, <2>1 DEF IsSchedule
  <2> QED BY <2>2 DEF Min, Shorter
<1> QED BY <1>2, <1>3, <1>4 DEF IsSchedule

THEOREM Lattice ==
  ASSUME NEW f \in [Nat -> Delays], NEW g \in [Nat -> Delays], NEW h \in [Nat -> Delays]
  PROVE  /\ Max(f, f) = f /\ Min(f, f) = f
         /\ Max(f, g) = Max(g, f) /\ Min(f, g) = Min(g, f)
         /\ Max(f, Max(g, h)) = Max(Max(f, g), h)
         /\ Min(f, Min(g, h)) = Min(Min(f, g), h)
         /\ Max(f, Min(f, g)) = f /\ Min(f, Max(f, g)) = f
         /\ Max(f, Min(g, h)) = Min(Max(f, g), Max(f, h))
         /\ Min(f, Max(g, h)) = Max(Min(f, g), Min(f, h))
<1>1. \A i \in Nat : Laws(f[i], g[i], h[i])
  BY Pointwise
<1> USE <1>1 DEF Laws, Max, Min
<1>2. Max(f, f) = f /\ Min(f, f) = f
  OBVIOUS
<1>3. Max(f, g) = Max(g, f) /\ Min(f, g) = Min(g, f)
  OBVIOUS
<1>4. Max(f, Max(g, h)) = Max(Max(f, g), h)
  OBVIOUS
<1>5. Min(f, Min(g, h)) = Min(Min(f, g), h)
  OBVIOUS
<1>6. Max(f, Min(f, g)) = f
  OBVIOUS
<1>7. Min(f, Max(f, g)) = f
  OBVIOUS
<1>8. Max(f, Min(g, h)) = Min(Max(f, g), Max(f, h))
  OBVIOUS
<1>9. Min(f, Max(g, h)) = Max(Min(f, g), Min(f, h))
  OBVIOUS
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9

(* The idiom `max([schedule, recurs(n)])` is `upTo({ times: n })`: it keeps *)
(* the delays and stops behind n steps.                                    *)
THEOREM MaxRecurs ==
  ASSUME NEW f \in [Nat -> Delays], NEW n \in Nat
  PROVE  Max(f, Recurs(n)) = UpTo(f, n)
BY DEF Max, Recurs, UpTo, Longer, Delays, Stop

(* `min` with a schedule that never stops never stops, and never waits     *)
(* longer than that one.                                                   *)
THEOREM MinSpaced ==
  ASSUME NEW f \in [Nat -> Delays], NEW d \in Nat, NEW i \in Nat
  PROVE  Min(f, Spaced(d))[i] \in 0..d
BY DEF Min, Spaced, Shorter, Delays, Stop

THEOREM Safety == Highest \in Nat /\ Spec => []IsLattice
<1> SUFFICES ASSUME Highest \in Nat PROVE Spec => []IsLattice
  OBVIOUS
<1>1. Init => a \in Delays /\ b \in Delays /\ c \in Delays
  BY DEF Init, Delays, Stop
<1>2. (a \in Delays /\ b \in Delays /\ c \in Delays) /\ [Next]_<<a, b, c>>
        => (a \in Delays /\ b \in Delays /\ c \in Delays)'
  BY DEF Next
<1>3. a \in Delays /\ b \in Delays /\ c \in Delays => IsLattice
  BY Pointwise DEF IsLattice
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec
===============================================================================
