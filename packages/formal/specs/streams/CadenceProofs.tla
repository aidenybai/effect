----------------------------- MODULE CadenceProofs ----------------------------
EXTENDS Cadence, TLAPS

Live == {"running", "waiting", "interrupted"}

Counted ==
  /\ phase = "idle" <=> op = "none"
  /\ phase = "idle" <=> mode = "none"
  /\ phase = "idle" => steps = 0 /\ runs = <<>> /\ at = 0
  /\ phase \in Live => Len(runs) = steps + Lead - 1
  /\ phase \in {"exhausted", "quit"} => Len(runs) <= Times + Lead

(* What the rules say about a run that starts at s behind the first n.     *)
Follows(s, n) ==
  /\ n > 0 => runs[n][2] <= s
  /\ mode = "spaced" /\ n > 0 => s = runs[n][2] + Interval
  /\ mode = "windowed" /\ n + 1 > Lead =>
       OnGrid(s) /\ (n > 0 => runs[n][2] < s /\ s <= runs[n][2] + Interval)
  /\ mode = "fixed" /\ n + 1 > Lead =>
       \/ OnGrid(s) /\ (n > 0 => s <= runs[n][2] + Interval)
       \/ n > 0 /\ s = runs[n][2] /\ runs[n][2] > runs[n][1] + Interval
  /\ mode \in {"fixed", "windowed"} /\ n + 1 > Lead /\ Short(n) =>
       s = base + (n + 1 - Lead) * Interval

History == \A i \in 1..Len(runs) : runs[i][1] <= runs[i][2] /\ Follows(runs[i][1], i - 1)

Pending == phase \in Live => Follows(at, Len(runs)) /\ (steps > 0 => base <= at)

Inv == TypeOK /\ Counted /\ History /\ Pending

LEMMA Monotone ==
  ASSUME NEW x \in Int, NEW y \in Int, NEW d \in Nat, x <= y
  PROVE  x * d <= y * d
OBVIOUS

LEMMA Grid ==
  ASSUME Constants, NEW a \in Nat, NEW k \in Nat, NEW c \in Nat, c < Interval,
         a * Interval + c < k * Interval, k * Interval <= a * Interval + c + Interval
  PROVE  k = a + 1
<1>1. Interval \in Nat \ {0}
  BY DEF Constants
<1>2. (a + 2) * Interval = a * Interval + 2 * Interval
  BY <1>1
<1>3. ~(k <= a)
  <2>1. k <= a => k * Interval <= a * Interval
    BY <1>1, Monotone
  <2>2. a * Interval \in Int /\ k * Interval \in Int
    BY <1>1
  <2> QED BY <2>1, <2>2
<1>4. ~(a + 2 <= k)
  <2>1. a + 2 <= k => (a + 2) * Interval <= k * Interval
    BY <1>1, Monotone
  <2>2. a * Interval \in Int /\ k * Interval \in Int
    BY <1>1
  <2> QED BY <1>1, <1>2, <2>1, <2>2
<1> QED BY <1>3, <1>4

(* The first boundary is one interval behind the base.                     *)
LEMMA FirstBoundary ==
  ASSUME Constants, NEW end \in Nat, NEW next \in Nat, Boundary(end, end, next)
  PROVE  next = end + Interval /\ (\E k \in 0..next : next = end + k * Interval)
<1>1. PICK k \in 1..(end - end + 1) : next = end + k * Interval
  BY DEF Boundary
<1>2. k = 1 /\ Interval \in Nat \ {0}
  BY <1>1 DEF Constants
<1>3. next = end + Interval /\ 1 \in 0..next /\ next = end + 1 * Interval
  BY <1>1, <1>2
<1> QED BY <1>3

LEMMA LaterBoundary ==
  ASSUME Constants, NEW from \in Nat, NEW end \in Nat, NEW next \in Nat, from <= end,
         Boundary(from, end, next)
  PROVE  \E k \in 0..next : next = from + k * Interval
<1>1. PICK k \in 1..(end - from + 1) : next = from + k * Interval
  BY DEF Boundary
<1>2. k \in Nat /\ Interval \in Int /\ 1 <= Interval
  BY <1>1 DEF Constants
<1>3. 1 * k <= Interval * k
  BY <1>2, Monotone
<1>4. k \in 0..next
  BY <1>1, <1>2, <1>3
<1> QED BY <1>1, <1>4

LEMMA InitInv == Constants /\ Init => Inv
BY DEF Constants, Init, Inv, TypeOK, Counted, History, Pending, Live

LEMMA StartInv ==
  ASSUME Constants, Inv, NEW o \in {"repeat", "retry", "schedule"},
         NEW m \in {"spaced", "fixed", "windowed"}, Start(o, m)
  PROVE  Inv'
<1>1. /\ phase = "idle" /\ op' = o /\ mode' = m /\ runs' = <<>> /\ runs = <<>>
      /\ steps = 0 /\ at = 0 /\ base \in Nat /\ Len(runs') = 0
      /\ Interval \in Nat \ {0} /\ Times \in Nat
  BY DEF Start, Inv, TypeOK, Counted, Constants
<1>2. History'
  BY <1>1 DEF History
<1>3. CASE o # "schedule"
  <2>1. phase' = "running" /\ UNCHANGED <<base, steps, at>> /\ Lead' = 1
    BY <1>1, <1>3 DEF Start, Lead
  <2>2. TypeOK' /\ Counted'
    BY <1>1, <2>1 DEF TypeOK, Counted, Live
  <2>3. Pending'
    BY <1>1, <2>1 DEF Pending, Follows
  <2> QED BY <1>2, <2>2, <2>3 DEF Inv
<1>4. CASE o = "schedule"
  <2>1. Ask(m, 0) /\ Lead' = 0 /\ base' = 0
    BY <1>1, <1>4 DEF Start, Ask, Lead
  <2>2. CASE Times = 0
    <3>1. phase' = "exhausted" /\ UNCHANGED <<steps, at>>
      BY <1>1, <2>1, <2>2 DEF Ask
    <3>2. TypeOK' /\ Counted' /\ Pending'
      BY <1>1, <1>4, <2>1, <3>1 DEF TypeOK, Counted, Pending, Live
    <3> QED BY <1>2, <3>2 DEF Inv
  <2>3. CASE Times # 0
    <3>1. /\ steps' = 1 /\ at' \in 0..Interval /\ Due(m, 0, 0, at')
          /\ phase' \in {"running", "waiting"}
      BY <1>1, <2>1, <2>3 DEF Ask
    <3>2. TypeOK' /\ Counted'
      BY <1>1, <1>4, <2>1, <2>3, <3>1 DEF TypeOK, Counted, Live
    <3>3. m # "spaced" => at' = Interval /\ OnGrid(at)'
      <4>1. m # "spaced" => Boundary(0, 0, at')
        BY <1>1, <3>1 DEF Due
      <4>2. at' \in Nat
        BY <1>1, <3>1
      <4> QED BY <1>1, <2>1, <4>1, <4>2, FirstBoundary DEF OnGrid
    <3>4. Pending'
      BY <1>1, <2>1, <3>1, <3>3 DEF Pending, Follows
    <3> QED BY <1>2, <3>2, <3>4 DEF Inv
  <2> QED BY <2>2, <2>3
<1> QED BY <1>3, <1>4

(* What the end of a run leaves of the runs before it.                     *)
LEMMA Ended ==
  ASSUME Constants, Inv, phase = "running", NEW cost \in Nat,
         runs' = Append(runs, <<at, at + cost>>), UNCHANGED <<op, mode>>,
         steps > 0 => base' = base
  PROVE  /\ History'
         /\ runs' \in Seq(Nat \X Nat)
         /\ Len(runs') = Len(runs) + 1
         /\ runs'[Len(runs')] = <<at, at + cost>>
         /\ Short(Len(runs))' => Short(Len(runs)) /\ (Len(runs') > Lead => cost < Interval)
<1>1. /\ at \in Nat /\ runs \in Seq(Nat \X Nat) /\ Len(runs) \in Nat /\ base \in Nat
      /\ steps \in Nat /\ Interval \in Nat \ {0}
      /\ Len(runs) = steps + Lead - 1 /\ Lead \in {0, 1} /\ Lead' = Lead
  BY DEF Inv, TypeOK, Counted, Live, Lead, Constants
<1>2. runs' \in Seq(Nat \X Nat) /\ Len(runs') = Len(runs) + 1
  BY <1>1
<1>3. \A i \in 1..Len(runs) : runs'[i] = runs[i]
  BY <1>1
<1>4. runs'[Len(runs')] = <<at, at + cost>>
  BY <1>1, <1>2
<1>5. \A n \in 0..Len(runs) : Short(n)' <=> Short(n)
  BY <1>1, <1>3 DEF Short
<1>6. ASSUME NEW n \in 0..Len(runs), NEW s \in Nat, Follows(s, n) PROVE Follows(s, n)'
  <2>1. n + 1 > Lead => base' = base
    BY <1>1, <1>6
  <2>2. n > 0 => runs'[n] = runs[n]
    BY <1>3
  <2>3. n + 1 > Lead => (OnGrid(s)' <=> OnGrid(s))
    BY <2>1 DEF OnGrid
  <2> QED BY <1>1, <1>5, <1>6, <2>1, <2>2, <2>3 DEF Follows
<1>7. ASSUME NEW i \in 1..Len(runs')
      PROVE  runs'[i][1] <= runs'[i][2] /\ Follows(runs[i][1], i - 1)'
  <2>1. CASE i <= Len(runs)
    <3>1. /\ i \in 1..Len(runs) /\ i - 1 \in 0..Len(runs) /\ runs[i][1] \in Nat
          /\ runs[i][1] <= runs[i][2] /\ Follows(runs[i][1], i - 1)
      BY <1>1, <2>1 DEF Inv, History
    <3>2. runs'[i] = runs[i]
      BY <1>3, <3>1
    <3>3. \A s \in Nat : Follows(s, i - 1) => Follows(s, i - 1)'
      BY <1>6, <3>1
    <3> QED BY <3>1, <3>2, <3>3
  <2>2. CASE i = Len(runs) + 1
    <3>1. Follows(at, Len(runs))
      BY DEF Inv, Pending, Live
    <3>2. runs'[i] = <<at, at + cost>> /\ i - 1 = Len(runs) /\ Len(runs) \in 0..Len(runs)
      BY <1>1, <1>2, <1>4, <2>2
    <3>3. \A s \in Nat : Follows(s, i - 1) => Follows(s, i - 1)'
      BY <1>6, <3>2
    <3>4. runs'[i][1] = at /\ runs'[i][2] = at + cost
      BY <3>2
    <3> QED BY <1>1, <3>1, <3>2, <3>3, <3>4
  <2> QED BY <1>1, <1>2, <2>1, <2>2
<1>8. History'
  BY <1>7 DEF History
<1>9. Short(Len(runs))' => Short(Len(runs)) /\ (Len(runs') > Lead => cost < Interval)
  BY <1>1, <1>2, <1>3, <1>4 DEF Short
<1> QED BY <1>2, <1>4, <1>8, <1>9

LEMMA FinishInv ==
  ASSUME Constants, Inv, NEW cost \in Nat, Finish(cost)
  PROVE  Inv'
<1>0. PICK end \in Nat, n \in Nat : end = at + cost /\ n = Len(runs)
  BY DEF Inv, TypeOK
<1>1. /\ at \in Nat /\ runs \in Seq(Nat \X Nat) /\ n \in Nat /\ base \in Nat
      /\ steps \in 0..Times /\ Times \in Nat /\ Interval \in Nat \ {0}
      /\ n = steps + Lead - 1 /\ Lead \in {0, 1} /\ Lead' = Lead
      /\ op \in {"repeat", "retry", "schedule"} /\ mode \in {"spaced", "fixed", "windowed"}
      /\ phase = "running" /\ op' = op /\ mode' = mode /\ end \in Nat
      /\ runs' = Append(runs, <<at, end>>) /\ Ask(mode, end)
  BY <1>0 DEF Inv, TypeOK, Counted, Live, Lead, Constants, Finish
<1>2. base' = (IF steps = 0 THEN end ELSE base) /\ base' \in Nat
  BY <1>1 DEF Ask
<1>3. /\ History' /\ runs' \in Seq(Nat \X Nat) /\ Len(runs') = n + 1
      /\ runs'[n + 1] = <<at, end>>
      /\ Short(n + 1)' => Short(n) /\ (n + 1 > Lead => cost < Interval)
  <2>1. \A k \in Nat : k = Len(runs)' => (Short(k)' <=> Short(Len(runs))')
    BY DEF Short
  <2>2. steps > 0 => base' = base
    BY <1>1, <1>2
  <2>3. /\ History' /\ runs' \in Seq(Nat \X Nat) /\ Len(runs') = Len(runs) + 1
        /\ runs'[Len(runs')] = <<at, at + cost>>
        /\ Short(Len(runs))' => Short(Len(runs)) /\ (Len(runs') > Lead => cost < Interval)
    BY <1>0, <1>1, <2>2, Ended
  <2> QED BY <1>0, <1>1, <2>1, <2>3
<1>4. CASE steps = Times
  <2>1. phase' = "exhausted" /\ UNCHANGED <<steps, at>>
    BY <1>1, <1>4 DEF Ask
  <2>2. TypeOK' /\ Counted' /\ Pending'
    BY <1>1, <1>2, <1>3, <1>4, <2>1 DEF TypeOK, Counted, Pending, Live
  <2> QED BY <1>3, <2>2 DEF Inv
<1>5. CASE steps # Times
  <2>1. /\ steps' = steps + 1 /\ at' \in end..(end + Interval) /\ Due(mode, base', end, at')
        /\ phase' \in {"running", "waiting"}
    BY <1>1, <1>5 DEF Ask
  <2>2. at' \in Nat /\ end <= at' /\ at' <= end + Interval
    BY <1>1, <2>1
  <2>3. TypeOK' /\ Counted'
    BY <1>1, <1>2, <1>3, <1>5, <2>1, <2>2 DEF TypeOK, Counted, Live
  <2>4. base' <= end
    BY <1>0, <1>1, <1>2 DEF Inv, Pending, Live
  <2>5. runs'[n + 1][1] = at /\ runs'[n + 1][2] = end
    BY <1>3
  <2> DEFINE Behind == mode = "fixed" /\ steps > 0 /\ end > at + Interval
  <2>6. mode = "spaced" => at' = end + Interval
    BY <2>1 DEF Due
  <2>7. Behind => at' = end
    BY <2>1 DEF Due
  <2>8. mode # "spaced" /\ ~Behind => Boundary(base', end, at')
    BY <1>1, <2>1 DEF Due
  <2>9. Boundary(base', end, at') => OnGrid(at)' /\ end < at'
    BY <1>1, <1>2, <2>2, <2>4, LaterBoundary DEF OnGrid, Boundary
  <2>10. ASSUME mode # "spaced", Short(n + 1)'
         PROVE  at' = base' + (n + 2 - Lead) * Interval
    <3>1. CASE steps = 0
      <4>1. base' = end /\ n + 2 - Lead = 1 /\ ~Behind
        BY <1>1, <1>2, <3>1
      <4>2. at' = end + Interval
        BY <1>1, <2>2, <2>8, <2>10, <4>1, FirstBoundary
      <4> QED BY <1>1, <4>1, <4>2
    <3>2. CASE steps > 0
      <4>1. n + 1 > Lead /\ cost < Interval /\ Short(n) /\ base' = base
        BY <1>1, <1>2, <1>3, <2>10, <3>2
      <4>2. at = base + (n + 1 - Lead) * Interval
        BY <1>0, <1>1, <2>10, <4>1 DEF Inv, Pending, Live, Follows
      <4>3. ~Behind
        BY <1>0, <1>1, <4>1
      <4>4. Boundary(base, end, at')
        BY <2>8, <2>10, <4>1, <4>3
      <4>5. PICK k \in 1..(end - base + 1) : at' = base + k * Interval
        BY <4>4 DEF Boundary
      <4>6. k \in Nat /\ n + 1 - Lead \in Nat
        BY <1>1, <4>1, <4>5
      <4>7. (n + 1 - Lead) * Interval \in Int /\ k * Interval \in Int
        BY <1>1, <4>6
      <4>8. /\ (n + 1 - Lead) * Interval + cost < k * Interval
            /\ k * Interval <= (n + 1 - Lead) * Interval + cost + Interval
        BY <1>0, <1>1, <4>2, <4>4, <4>5, <4>7 DEF Boundary
      <4>9. k = n + 1 - Lead + 1
        BY <4>1, <4>6, <4>8, Grid
      <4>10. k = n + 2 - Lead
        BY <1>1, <4>9
      <4> QED BY <4>1, <4>5, <4>10
    <3> QED BY <1>1, <3>1, <3>2
  <2>11. Follows(at, n + 1)'
    <3>1. n + 1 > 0 /\ n + 1 + 1 > Lead /\ n + 1 + 1 - Lead = n + 2 - Lead
      BY <1>1
    <3>2. mode = "windowed" => OnGrid(at)' /\ end < at' /\ at' <= end + Interval
      BY <2>2, <2>8, <2>9
    <3>3. mode = "fixed" => \/ OnGrid(at)' /\ at' <= end + Interval
                            \/ at' = end /\ end > at + Interval
      BY <2>2, <2>7, <2>8, <2>9
    <3> QED BY <1>1, <2>2, <2>5, <2>6, <2>10, <3>1, <3>2, <3>3 DEF Follows
  <2>12. Pending'
    BY <1>3, <2>2, <2>4, <2>11, <1>1, <1>2 DEF Pending
  <2> QED BY <1>3, <2>3, <2>12 DEF Inv
<1> QED BY <1>4, <1>5

LEMMA QuitInv ==
  ASSUME Constants, Inv, NEW cost \in Nat, Quit(cost)
  PROVE  Inv'
<1>1. /\ phase = "running" /\ phase' = "quit" /\ runs' = Append(runs, <<at, at + cost>>)
      /\ UNCHANGED <<op, mode, base, steps, at>> /\ Lead' = Lead
  BY DEF Quit, Lead
<1>2. History' /\ runs' \in Seq(Nat \X Nat) /\ Len(runs') = Len(runs) + 1
  BY <1>1, Ended
<1>3. Len(runs) = steps + Lead - 1 /\ steps <= Times /\ Lead \in {0, 1} /\ steps \in Nat /\ Times \in Nat
  BY <1>1 DEF Inv, TypeOK, Counted, Live, Lead, Constants
<1>4. TypeOK' /\ Counted' /\ Pending'
  BY <1>1, <1>2, <1>3 DEF Inv, TypeOK, Counted, Pending, Live
<1> QED BY <1>2, <1>4 DEF Inv

LEMMA PhaseInv ==
  ASSUME Constants, Inv, Wake \/ Interrupt \/ UNCHANGED vars
  PROVE  Inv'
<1>1. /\ UNCHANGED <<op, mode, base, steps, at, runs>>
      /\ phase' = phase \/ (phase \in Live /\ phase' \in Live)
  BY DEF Wake, Interrupt, vars, Live
<1>2. TypeOK' /\ Counted'
  BY <1>1 DEF Inv, TypeOK, Counted, Live, Lead
<1>3. History' /\ Pending'
  BY <1>1 DEF Inv, History, Pending, Follows, Short, OnGrid, Lead
<1> QED BY <1>2, <1>3 DEF Inv

LEMMA NextInv == Constants /\ MaxCost \in Nat /\ Inv /\ [Next]_vars => Inv'
BY StartInv, FinishInv, QuitInv, PhaseInv DEF Next

LEMMA Consequences ==
  Constants /\ Inv => Limited /\ Sequential /\ Spaced /\ Windowed /\ Fixed /\ NoDrift
<1> SUFFICES ASSUME Constants, Inv
             PROVE  Limited /\ Sequential /\ Spaced /\ Windowed /\ Fixed /\ NoDrift
  OBVIOUS
<1>1. /\ runs \in Seq(Nat \X Nat) /\ Len(runs) \in Nat /\ Lead \in {0, 1} /\ Times \in Nat
      /\ steps \in 0..Times
  BY DEF Inv, TypeOK, Lead, Constants
<1>2. \A i \in 1..Len(runs) : runs[i][1] <= runs[i][2] /\ Follows(runs[i][1], i - 1)
  BY DEF Inv, History
<1>3. Limited
  BY <1>1 DEF Limited, Inv, TypeOK, Counted, Live
<1>4. Sequential /\ Spaced
  <2>1. \A i \in 1..(Len(runs) - 1) : i + 1 \in 1..Len(runs) /\ i + 1 - 1 = i /\ i > 0
    BY <1>1
  <2>2. \A i \in 1..(Len(runs) - 1) : Follows(runs[i + 1][1], i)
    BY <1>2, <2>1
  <2> QED BY <1>1, <1>2, <2>1, <2>2 DEF Sequential, Spaced, Follows
<1>5. Windowed /\ Fixed
  BY <1>1, <1>2 DEF Windowed, Fixed, Follows
<1>6. NoDrift
  <2> SUFFICES ASSUME mode \in {"fixed", "windowed"}, NEW i \in 1..Len(runs), i > Lead, Short(i - 1)
               PROVE  runs[i][1] = base + (i - Lead) * Interval
    BY DEF NoDrift
  <2>1. Follows(runs[i][1], i - 1) /\ i - 1 + 1 > Lead /\ i - 1 + 1 - Lead = i - Lead
    BY <1>1, <1>2
  <2> QED BY <2>1 DEF Follows
<1> QED BY <1>3, <1>4, <1>5, <1>6

THEOREM Safety ==
  ASSUME Constants, MaxCost \in Nat
  PROVE  Spec => [](TypeOK /\ Limited /\ Sequential /\ Spaced /\ Windowed /\ Fixed /\ NoDrift)
<1>1. Inv => TypeOK
  BY DEF Inv
<1> QED BY <1>1, InitInv, NextInv, Consequences, PTL DEF Spec
===============================================================================
