------------------------------- MODULE PlanProofs -----------------------------
EXTENDS Plan, TLAPS

(* Where the attempt that is active comes from.                            *)
Current == phase = "running" =>
  /\ step \in 1..Steps
  /\ 1 <= try
  /\ try <= Limit(step)
  /\ Len(log) = 0 => step = 1 /\ try = 1
  /\ Len(log) > 0 => Follows(Len(log), step, try) /\ log[Len(log)][3] \in {"failed", "fatal"}

Idle == phase = "idle" => log = <<>> /\ out = <<>> /\ got = FALSE

Ended == Exhausted /\ (phase = "failed" => Len(log) > 0)

(* Under "strict", every element comes from the step that is active, and   *)
(* none was emitted when `got` is false.                                   *)
Partial == kind = "strict" =>
  /\ \A i \in 1..Len(out) : 1 <= out[i] /\ out[i] <= Len(log) + 1
  /\ phase = "running" /\ ~got => out = <<>>
  /\ phase = "running" => \A i \in 1..Len(out) :
       /\ got
       /\ out[i] <= Len(log) => log[out[i]][1] = step

Inv == TypeOK /\ Limited /\ InOrder /\ Final /\ Protected /\ Current /\ Idle /\ Ended /\ Partial

LEMMA InitInv == Constants /\ Init => Inv
BY DEF Constants, Init, Inv, TypeOK, Limited, InOrder, Final, Protected, Current, Idle, Ended,
       Exhausted, Partial

LEMMA StartInv ==
  ASSUME Constants, Inv, NEW k \in {"effect", "stream", "strict"}, Start(k)
  PROVE  Inv'
<1>1. /\ phase = "idle" /\ kind' = k /\ phase' = "running" /\ step' = 1 /\ try' = 1
      /\ got = FALSE /\ got' = FALSE /\ out = <<>> /\ out' = <<>> /\ log = <<>> /\ log' = <<>>
      /\ Len(log') = 0 /\ Len(out') = 0
  BY DEF Start, Inv, Idle
<1>2. TypeOK' /\ 1 <= Limit(1) /\ 1 \in 1..Steps
  BY <1>1 DEF TypeOK, Constants, Limit
<1>3. Limited' /\ InOrder' /\ Final' /\ Protected' /\ Idle' /\ Ended' /\ Partial'
  BY <1>1 DEF Limited, InOrder, Final, Protected, Idle, Ended, Exhausted, Partial
<1>4. Current'
  BY <1>1, <1>2 DEF Current, Limit
<1> QED BY <1>2, <1>3, <1>4 DEF Inv

(* What the end of an attempt leaves of the attempts before it.            *)
LEMMA Settled ==
  ASSUME Constants, Inv, phase = "running", NEW outcome \in Outcomes,
         log' = Append(log, <<step, try, outcome>>), UNCHANGED <<kind, out>>
  PROVE  /\ Limited' /\ InOrder' /\ Final' /\ Protected'
         /\ log' \in Seq((1..Steps) \X Nat \X Outcomes)
         /\ Len(log') = Len(log) + 1 /\ Len(log) \in Nat
         /\ log'[Len(log) + 1] = <<step, try, outcome>>
         /\ \A i \in 1..Len(log) : log'[i] = log[i]
<1>1. /\ log \in Seq((1..Steps) \X Nat \X Outcomes) /\ Len(log) \in Nat
      /\ step \in 1..Steps /\ try \in Nat /\ 1 <= try /\ try <= Limit(step)
      /\ Len(log) = 0 => step = 1 /\ try = 1
      /\ Len(log) > 0 => Follows(Len(log), step, try) /\ log[Len(log)][3] \in {"failed", "fatal"}
  BY DEF Inv, TypeOK, Current
<1>2. /\ Len(log') = Len(log) + 1
      /\ log'[Len(log) + 1] = <<step, try, outcome>>
      /\ log' \in Seq((1..Steps) \X Nat \X Outcomes)
      /\ \A i \in 1..Len(log) : log'[i] = log[i]
  BY <1>1
<1>3. /\ log'[Len(log) + 1][1] = step /\ log'[Len(log) + 1][2] = try
      /\ log'[Len(log) + 1][3] = outcome
  BY <1>2
<1>4. \A i \in 1..Len(log') : i \in 1..Len(log) \/ i = Len(log) + 1
  BY <1>1, <1>2
<1>5. Limited'
  BY <1>1, <1>2, <1>3, <1>4 DEF Limited, Inv
<1>6. Final'
  <2> SUFFICES ASSUME NEW i \in 1..Len(log'), i < Len(log')
               PROVE  log'[i][3] \in {"failed", "fatal"}
    BY DEF Final
  <2>1. i \in 1..Len(log) /\ log'[i] = log[i] /\ (i = Len(log) \/ i < Len(log))
    BY <1>1, <1>2
  <2> QED BY <1>1, <2>1 DEF Inv, Final
<1>7. InOrder'
  <2>1. Len(log') > 0 => log'[1][1] = 1 /\ log'[1][2] = 1
    <3>1. CASE Len(log) = 0
      BY <1>1, <1>2, <1>3, <3>1
    <3>2. CASE Len(log) > 0
      BY <1>1, <1>2, <3>2 DEF Inv, InOrder
    <3> QED BY <1>1, <3>1, <3>2
  <2>2. ASSUME NEW i \in 1..(Len(log') - 1)
        PROVE  Follows(i, log[i + 1][1], log[i + 1][2])'
    <3>1. i \in 1..Len(log) /\ log'[i] = log[i]
      BY <1>1, <1>2
    <3>2. CASE i = Len(log)
      <4>1. Follows(i, step, try)
        BY <1>1, <3>1, <3>2
      <4>2. log'[i + 1][1] = step /\ log'[i + 1][2] = try
        BY <1>3, <3>2
      <4> QED BY <3>1, <4>1, <4>2 DEF Follows
    <3>3. CASE i < Len(log)
      <4>1. i \in 1..(Len(log) - 1) /\ i + 1 \in 1..Len(log)
        BY <1>1, <3>1, <3>3
      <4>2. Follows(i, log[i + 1][1], log[i + 1][2]) /\ log'[i + 1] = log[i + 1]
        BY <1>2, <4>1 DEF Inv, InOrder
      <4> QED BY <3>1, <4>2 DEF Follows
    <3> QED BY <1>1, <3>1, <3>2, <3>3
  <2> QED BY <2>1, <2>2 DEF InOrder
<1>8. Protected'
  <2> SUFFICES ASSUME kind = "strict", NEW i \in 1..Len(out), NEW j \in 1..Len(log'), j >= out[i]
               PROVE  log'[j][1] = log'[out[i]][1]
    BY DEF Protected
  <2>1. out[i] \in Nat /\ 1 <= out[i] /\ out[i] <= Len(log) + 1
    BY DEF Inv, TypeOK, Partial
  <2>2. CASE out[i] = Len(log) + 1
    BY <1>1, <1>2, <2>1, <2>2
  <2>3. CASE out[i] <= Len(log)
    <3>1. out[i] \in 1..Len(log) /\ log'[out[i]] = log[out[i]] /\ log[out[i]][1] = step
      BY <1>1, <1>2, <2>1, <2>3 DEF Inv, Partial
    <3>2. CASE j = Len(log) + 1
      BY <1>3, <3>1, <3>2
    <3>3. CASE j \in 1..Len(log)
      BY <1>2, <3>1, <3>3 DEF Inv, Protected
    <3> QED BY <1>4, <3>2, <3>3
  <2> QED BY <1>1, <2>1, <2>2, <2>3
<1> QED BY <1>1, <1>2, <1>5, <1>6, <1>7, <1>8

LEMMA FailInv ==
  ASSUME Constants, Inv, NEW outcome \in {"failed", "fatal"}, Fail(outcome)
  PROVE  Inv'
<1>1. /\ phase = "running" /\ log' = Append(log, <<step, try, outcome>>)
      /\ UNCHANGED <<kind, out>> /\ outcome \in Outcomes /\ step \in 1..Steps /\ try \in Nat
      /\ 1 <= try /\ try <= Limit(step) /\ Steps \in Nat
      /\ \A s \in 1..Steps : Limit(s) \in Nat /\ 1 <= Limit(s)
      /\ kind \in {"none", "effect", "stream", "strict"} /\ got \in BOOLEAN /\ out \in Seq(Nat)
  BY DEF Fail, Outcomes, Inv, Current, TypeOK, Constants, Limit
<1>2. /\ Limited' /\ InOrder' /\ Final' /\ Protected'
      /\ log' \in Seq((1..Steps) \X Nat \X Outcomes)
      /\ Len(log') = Len(log) + 1 /\ Len(log) \in Nat
      /\ log'[Len(log) + 1] = <<step, try, outcome>>
      /\ \A i \in 1..Len(log) : log'[i] = log[i]
  BY <1>1, Settled
<1>3. /\ log'[Len(log')][1] = step /\ log'[Len(log')][2] = try /\ log'[Len(log')][3] = outcome
      /\ Len(log') > 0
  BY <1>2
<1>4. kind = "strict" => \A i \in 1..Len(out) :
        /\ out[i] \in 1..(Len(log) + 1)
        /\ got
        /\ log'[out[i]][1] = step
  <2> SUFFICES ASSUME kind = "strict", NEW i \in 1..Len(out)
               PROVE  out[i] \in 1..(Len(log) + 1) /\ got /\ log'[out[i]][1] = step
    OBVIOUS
  <2>1. out[i] \in Nat /\ 1 <= out[i] /\ out[i] <= Len(log) + 1 /\ got
    BY <1>1 DEF Inv, Partial
  <2>2. CASE out[i] = Len(log) + 1
    BY <1>2, <2>1, <2>2
  <2>3. CASE out[i] <= Len(log)
    BY <1>1, <1>2, <2>1, <2>3 DEF Inv, Partial
  <2> QED BY <1>2, <2>1, <2>2, <2>3
<1>5. CASE outcome = "failed" /\ try < Limit(step)
  <2>1. try' = try + 1 /\ UNCHANGED <<phase, step, got>> /\ Limit(step)' = Limit(step)
    BY <1>5 DEF Fail, Limit
  <2>2. TypeOK' /\ Idle' /\ Ended'
    BY <1>1, <1>2, <2>1 DEF Inv, TypeOK, Idle, Ended, Exhausted
  <2>3. Current'
    <3>1. Follows(Len(log), step, try)'
      BY <1>3, <1>5, <2>1 DEF Follows
    <3> QED BY <1>1, <1>3, <1>5, <2>1, <3>1 DEF Current
  <2>4. Partial'
    BY <1>1, <1>2, <1>4, <2>1 DEF Inv, Partial
  <2> QED BY <1>2, <2>2, <2>3, <2>4 DEF Inv
<1>6. CASE ~(outcome = "failed" /\ try < Limit(step)) /\ (step = Steps \/ (kind = "strict" /\ got))
  <2>1. phase' = "failed" /\ UNCHANGED <<step, try, got>>
    BY <1>6 DEF Fail
  <2>2. outcome = "fatal" \/ (outcome = "failed" /\ try = Limit(step))
    BY <1>1, <1>6
  <2>3. Ended'
    BY <1>1, <1>3, <1>6, <2>1, <2>2 DEF Ended, Exhausted, Limit
  <2>4. TypeOK' /\ Idle' /\ Current' /\ Partial'
    BY <1>1, <1>2, <1>4, <2>1 DEF Inv, TypeOK, Idle, Current, Partial
  <2> QED BY <1>2, <2>3, <2>4 DEF Inv
<1>7. CASE ~(outcome = "failed" /\ try < Limit(step)) /\ ~(step = Steps \/ (kind = "strict" /\ got))
  <2>1. step' = step + 1 /\ try' = 1 /\ got' = FALSE /\ UNCHANGED phase
    BY <1>7 DEF Fail
  <2>2. outcome = "fatal" \/ (outcome = "failed" /\ try = Limit(step))
    BY <1>1, <1>7
  <2>3. step + 1 \in 1..Steps
    BY <1>1, <1>7
  <2>4. TypeOK' /\ Idle' /\ Ended'
    BY <1>1, <1>2, <2>1, <2>3 DEF Inv, TypeOK, Idle, Ended, Exhausted
  <2>5. Current'
    <3>1. Follows(Len(log), step, try)'
      BY <1>3, <2>1, <2>2 DEF Follows, Limit
    <3>2. (1 <= try /\ try <= Limit(step))'
      BY <1>1, <2>1, <2>3 DEF Limit
    <3> QED BY <1>3, <2>1, <2>3, <3>1, <3>2 DEF Current
  <2>6. Partial'
    <3>1. kind = "strict" => out = <<>>
      BY <1>1, <1>7 DEF Inv, Partial
    <3> QED BY <1>1, <3>1 DEF Partial
  <2> QED BY <1>2, <2>4, <2>5, <2>6 DEF Inv
<1> QED BY <1>5, <1>6, <1>7

LEMMA StopInv ==
  ASSUME Constants, Inv, NEW outcome \in {"succeeded", "died", "interrupted"}, Stop(outcome)
  PROVE  Inv'
<1>1. /\ phase = "running" /\ phase' = outcome /\ log' = Append(log, <<step, try, outcome>>)
      /\ UNCHANGED <<kind, step, try, got, out>> /\ outcome \in Outcomes
  BY DEF Stop, Outcomes
<1>2. /\ Limited' /\ InOrder' /\ Final' /\ Protected'
      /\ log' \in Seq((1..Steps) \X Nat \X Outcomes)
      /\ Len(log') = Len(log) + 1 /\ Len(log) \in Nat
  BY <1>1, Settled
<1>3. TypeOK' /\ Current' /\ Idle' /\ Ended'
  BY <1>1, <1>2 DEF Inv, TypeOK, Current, Idle, Ended, Exhausted
<1>4. Partial'
  BY <1>1, <1>2 DEF Inv, Partial, TypeOK
<1> QED BY <1>2, <1>3, <1>4 DEF Inv

LEMMA EmitInv ==
  ASSUME Constants, Inv, Emit
  PROVE  Inv'
<1>1. /\ phase = "running" /\ out' = Append(out, Len(log) + 1) /\ got' = TRUE
      /\ UNCHANGED <<kind, phase, step, try, log>> /\ out \in Seq(Nat) /\ Len(log) \in Nat
  BY DEF Emit, Inv, TypeOK
<1>2. /\ out' \in Seq(Nat) /\ Len(out') = Len(out) + 1 /\ Len(out) \in Nat
      /\ out'[Len(out) + 1] = Len(log) + 1
      /\ \A i \in 1..Len(out) : out'[i] = out[i]
      /\ \A i \in 1..Len(out') : i \in 1..Len(out) \/ i = Len(out) + 1
  BY <1>1
<1>3. TypeOK' /\ Idle' /\ Ended'
  BY <1>1, <1>2 DEF Inv, TypeOK, Idle, Ended, Exhausted
<1>4. Limited' /\ InOrder' /\ Final' /\ Current'
  BY <1>1 DEF Inv, Limited, InOrder, Final, Current, Follows, Limit
<1>5. Partial'
  BY <1>1, <1>2 DEF Inv, Partial
<1>6. Protected'
  <2> SUFFICES ASSUME kind = "strict", NEW i \in 1..Len(out'), NEW j \in 1..Len(log), j >= out'[i]
               PROVE  log[j][1] = log[out'[i]][1]
    BY <1>1 DEF Protected
  <2>1. i # Len(out) + 1
    BY <1>1, <1>2
  <2> QED BY <1>2, <2>1 DEF Inv, Protected
<1> QED BY <1>3, <1>4, <1>5, <1>6 DEF Inv

LEMMA StutterInv == Inv /\ UNCHANGED vars => Inv'
BY DEF vars, Inv, TypeOK, Limited, InOrder, Final, Protected, Current, Idle, Ended, Exhausted,
       Partial, Follows, Limit

THEOREM Safety ==
  ASSUME Constants
  PROVE  Spec => [](TypeOK /\ Limited /\ InOrder /\ Final /\ Exhausted /\ Protected)
<1>1. Inv /\ [Next]_vars => Inv'
  BY StartInv, FailInv, StopInv, EmitInv, StutterInv DEF Next
<1>2. Inv => TypeOK /\ Limited /\ InOrder /\ Final /\ Exhausted /\ Protected
  BY DEF Inv, Ended
<1> QED BY <1>1, <1>2, InitInv, PTL DEF Spec
===============================================================================
