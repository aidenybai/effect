----------------------------- MODULE LatestProofs ----------------------------
EXTENDS Latest, TLAPS

Idle == phase = "idle" => out = <<>>

Inv == TypeOK /\ OneByOne /\ Counted /\ Complete /\ Released /\ Idle

LEMMA InitInv == Init => Inv
BY DEF Init, Inv, TypeOK, OneByOne, Counted, IsPath, IsCounted, Complete, Released, Idle

LEMMA StartInv ==
  ASSUME Most \in Nat, Inv, Start
  PROVE  Inv'
BY DEF Start, Inv, TypeOK, OneByOne, Counted, IsPath, IsCounted, Complete, Released, Idle

LEMMA ShowsPath ==
  ASSUME left \in Nat, right \in Nat,
         NEW pairs, pairs \in Seq(Nat \X Nat), IsPath(pairs), IsCounted(pairs),
         NEW more, Shows(pairs, more)
  PROVE  more \in Seq(Nat \X Nat) /\ IsPath(more) /\ IsCounted(more)
<1>1. PICK l \in 1..left, r \in 1..right : Follows(pairs, <<l, r>>) /\ more = Append(pairs, <<l, r>>)
  BY DEF Shows
<1>2. /\ pairs \in Seq(Nat \X Nat) /\ Len(pairs) \in Nat /\ l \in Nat /\ r \in Nat
      /\ pairs = <<>> <=> Len(pairs) = 0
      /\ \A i \in 1..Len(pairs) : pairs[i] \in Nat \X Nat
  BY <1>1
<1>3. /\ more \in Seq(Nat \X Nat) /\ Len(more) = Len(pairs) + 1
      /\ more[Len(pairs) + 1] = <<l, r>>
      /\ \A i \in 1..Len(pairs) : more[i] = pairs[i]
      /\ \A i \in 1..Len(more) : i \in 1..Len(pairs) \/ i = Len(pairs) + 1
  BY <1>1, <1>2
<1>4. CASE pairs = <<>>
  <2>1. l = 1 /\ r = 1 /\ Len(pairs) = 0
    BY <1>1, <1>2, <1>4 DEF Follows
  <2>2. more[1] = <<1, 1>> /\ Len(more) = 1
    BY <1>3, <2>1
  <2> QED BY <1>3, <2>2 DEF IsPath, IsCounted
<1>5. CASE pairs # <<>>
  <2>1. PICK a \in Nat, b \in Nat : pairs[Len(pairs)] = <<a, b>>
    BY <1>2, <1>5
  <2>2. Len(pairs) > 0 /\ a + b = Len(pairs) + 1
    BY <1>2, <1>5, <2>1 DEF IsCounted
  <2>3. (l = a + 1 /\ r = b) \/ (l = a /\ r = b + 1)
    BY <1>1, <1>5, <2>1 DEF Follows
  <2>4. IsCounted(more)
    BY <1>2, <1>3, <2>2, <2>3 DEF IsCounted
  <2>5. IsPath(more)
    <3>1. more[1] = <<1, 1>>
      BY <1>2, <1>3, <1>5, <2>2 DEF IsPath
    <3>2. ASSUME NEW i \in 1..(Len(more) - 1)
          PROVE  \/ more[i + 1] = <<more[i][1] + 1, more[i][2]>>
                 \/ more[i + 1] = <<more[i][1], more[i][2] + 1>>
      <4>1. CASE i = Len(pairs)
        BY <1>3, <2>1, <2>2, <2>3, <4>1
      <4>2. CASE i \in 1..(Len(pairs) - 1)
        <5>1. more[i] = pairs[i] /\ more[i + 1] = pairs[i + 1]
          BY <1>2, <1>3, <4>2
        <5> QED BY <4>2, <5>1 DEF IsPath
      <4> QED BY <1>2, <1>3, <4>1, <4>2
    <3> QED BY <3>1, <3>2 DEF IsPath
  <2> QED BY <1>3, <2>4, <2>5
<1> QED BY <1>4, <1>5

LEMMA ShowInv ==
  ASSUME Inv, Show
  PROVE  out' \in Seq(Nat \X Nat) /\ OneByOne' /\ Counted'
<1>1. left \in Nat /\ right \in Nat /\ out \in Seq(Nat \X Nat) /\ IsPath(out) /\ IsCounted(out)
  BY DEF Inv, TypeOK, OneByOne, Counted
<1>2. CASE Shows(out, out')
  BY <1>1, <1>2, ShowsPath DEF OneByOne, Counted
<1>3. CASE \E l \in 1..left, r \in 1..right :
             /\ Shows(out, Append(out, <<l, r>>))
             /\ Shows(Append(out, <<l, r>>), out')
  <2>1. PICK l \in 1..left, r \in 1..right :
             /\ Shows(out, Append(out, <<l, r>>))
             /\ Shows(Append(out, <<l, r>>), out')
    BY <1>3
  <2>2. PICK one : one = Append(out, <<l, r>>)
    OBVIOUS
  <2>3. one \in Seq(Nat \X Nat) /\ IsPath(one) /\ IsCounted(one)
    BY <1>1, <2>1, <2>2, ShowsPath
  <2>4. Shows(one, out')
    BY <2>1, <2>2
  <2> QED BY <1>1, <2>3, <2>4, ShowsPath DEF OneByOne, Counted
<1> QED BY <1>2, <1>3 DEF Show

LEMMA AdvanceInv ==
  ASSUME Inv, Advance
  PROVE  Inv'
<1>1. /\ phase = "running" /\ UNCHANGED <<left, right>> /\ open' \in 0..2
      /\ phase' = "running" \/ (phase' = "succeeded" /\ IsComplete(out') /\ open' = 0)
  BY DEF Advance, Inv, TypeOK
<1>2. out' \in Seq(Nat \X Nat) /\ OneByOne' /\ Counted'
  <2>1. CASE UNCHANGED out
    BY <2>1 DEF Inv, TypeOK, OneByOne, Counted, IsPath, IsCounted
  <2>2. CASE Show
    BY <2>2, ShowInv
  <2> QED BY <2>1, <2>2 DEF Advance
<1>3. TypeOK' /\ Complete' /\ Released' /\ Idle'
  BY <1>1, <1>2 DEF Inv, TypeOK, Complete, Released, Idle, IsComplete
<1> QED BY <1>2, <1>3 DEF Inv

LEMMA OtherInv ==
  ASSUME Inv, Interrupt \/ UNCHANGED vars
  PROVE  Inv'
BY DEF Interrupt, vars, Inv, TypeOK, OneByOne, Counted, IsPath, IsCounted, Complete, Released, Idle, IsComplete

LEMMA TotalHolds == Inv => Total
<1> SUFFICES ASSUME Inv, phase = "succeeded"
             PROVE  Len(out) = IF left = 0 \/ right = 0 THEN 0 ELSE left + right - 1
  BY DEF Total
<1>1. IsComplete(out) /\ out \in Seq(Nat \X Nat) /\ left \in Nat /\ right \in Nat
  BY DEF Inv, Complete, TypeOK
<1>2. CASE left = 0 \/ right = 0
  BY <1>1, <1>2 DEF IsComplete
<1>3. CASE ~(left = 0 \/ right = 0)
  <2>1. out # <<>> /\ out[Len(out)] = <<left, right>> /\ Len(out) \in Nat
    BY <1>1, <1>3 DEF IsComplete
  <2>2. Len(out) \in 1..Len(out)
    BY <1>1, <2>1
  <2>3. left + right = Len(out) + 1
    BY <2>1, <2>2 DEF Inv, Counted, IsCounted
  <2> QED BY <1>1, <1>3, <2>1, <2>3
<1> QED BY <1>2, <1>3

THEOREM Safety ==
  ASSUME Most \in Nat
  PROVE  Spec => [](TypeOK /\ OneByOne /\ Counted /\ Complete /\ Released /\ Total)
<1>1. Inv /\ [Next]_vars => Inv'
  BY StartInv, AdvanceInv, OtherInv DEF Next
<1>2. Inv => TypeOK /\ OneByOne /\ Counted /\ Complete /\ Released /\ Total
  BY TotalHolds DEF Inv
<1> QED BY <1>1, <1>2, InitInv, PTL DEF Spec
===============================================================================
