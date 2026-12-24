------------------------------ MODULE ShareProofs -----------------------------
EXTENDS Share, TLAPS

Inv == TypeOK /\ OneOpen /\ Released /\ NoGap /\ ToTheEnd

LEMMA InitInv == Init => Inv
BY DEF Init, Inv, TypeOK, Statuses, OneOpen, Released, NoGap, ToTheEnd

LEMMA StartInv ==
  ASSUME Inv, NEW c \in Consumers, Start(c)
  PROVE  Inv'
BY DEF Start, Inv, TypeOK, Statuses, OneOpen, Released, NoGap, ToTheEnd

LEMMA MoreHolds ==
  ASSUME Size \in Nat, runs \in Nat,
         NEW seen, seen \in Seq(Nat \X Nat),
         \A i \in 1..(Len(seen) - 1) : seen[i + 1] = <<seen[i][1], seen[i][2] + 1>>,
         NEW more, more \in More(seen)
  PROVE  /\ more \in Seq(Nat \X Nat)
         /\ \A i \in 1..(Len(more) - 1) : more[i + 1] = <<more[i][1], more[i][2] + 1>>
<1>1. CASE more = seen
  BY <1>1
<1>2. CASE more # seen
  <2>1. PICK run \in 1..runs, n \in 1..Size :
          /\ seen # <<>> => <<run, n>> = <<seen[Len(seen)][1], seen[Len(seen)][2] + 1>>
          /\ more = Append(seen, <<run, n>>)
    BY <1>2 DEF More
  <2>2. /\ run \in Nat /\ n \in Nat /\ Len(seen) \in Nat
        /\ Len(more) = Len(seen) + 1 /\ more[Len(seen) + 1] = <<run, n>>
        /\ \A j \in 1..Len(seen) : more[j] = seen[j]
        /\ more \in Seq(Nat \X Nat)
    BY <2>1
  <2>3. ASSUME NEW i \in 1..(Len(more) - 1)
        PROVE  more[i + 1] = <<more[i][1], more[i][2] + 1>>
    <3>1. CASE i = Len(seen)
      <4>1. seen # <<>>
        BY <2>2, <3>1
      <4> QED BY <2>1, <2>2, <3>1, <4>1
    <3>2. CASE i # Len(seen)
      <4>1. i \in 1..(Len(seen) - 1) /\ i + 1 \in 1..Len(seen) /\ i \in 1..Len(seen)
        BY <2>2, <3>2
      <4> QED BY <2>2, <4>1
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2

LEMMA WorkInv ==
  ASSUME Size \in Nat, Inv, Work
  PROVE  Inv'
<1>1. ASSUME NEW c \in Consumers
      PROVE  /\ out'[c] \in Seq(Nat \X Nat)
             /\ \A i \in 1..(Len(out'[c]) - 1) :
                  out'[c][i + 1] = <<out'[c][i][1], out'[c][i][2] + 1>>
  <2>1. out'[c] = out[c] \/ out'[c] \in More(out[c])
    BY DEF Work
  <2>2. /\ out[c] \in Seq(Nat \X Nat) /\ runs \in Nat
        /\ \A i \in 1..(Len(out[c]) - 1) : out[c][i + 1] = <<out[c][i][1], out[c][i][2] + 1>>
    BY DEF Inv, TypeOK, NoGap
  <2> QED BY <2>1, <2>2, MoreHolds
<1>2. NoGap'
  BY <1>1 DEF NoGap
<1>3. TypeOK' /\ OneOpen'
  <2>1. out' \in [Consumers -> Seq(Nat \X Nat)]
    BY <1>1 DEF Work
  <2>2. status' \in [Consumers -> Statuses]
    BY DEF Work
  <2>3. runs' \in Nat /\ open' \in SUBSET (1..runs') /\ OneOpen'
    BY DEF Work, Inv, TypeOK, OneOpen
  <2>4. over' \in BOOLEAN
    BY DEF Work, Inv, TypeOK
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF TypeOK
<1>4. Released'
  BY DEF Work, Released
<1>5. ToTheEnd'
  <2> SUFFICES ASSUME NEW c \in Consumers, status'[c] = "succeeded"
               PROVE  IsWhole(out'[c])
    BY DEF ToTheEnd, IsWhole
  <2>1. MayBe(c, status'[c])
    BY DEF Work
  <2>2. CASE status[c] = "running"
    BY <2>1, <2>2 DEF MayBe
  <2>3. CASE status[c] # "running"
    <3>1. status[c] = "succeeded" /\ out'[c] = out[c]
      BY <2>1, <2>3 DEF MayBe, Work
    <3> QED BY <3>1 DEF Inv, ToTheEnd
  <2> QED BY <2>2, <2>3
<1> QED BY <1>2, <1>3, <1>4, <1>5 DEF Inv

LEMMA StutterInv ==
  ASSUME Inv, UNCHANGED vars
  PROVE  Inv'
BY DEF vars, Inv, TypeOK, OneOpen, Released, NoGap, ToTheEnd, IsWhole

THEOREM Safety ==
  ASSUME Size \in Nat
  PROVE  Spec => [](TypeOK /\ OneOpen /\ Released /\ NoGap /\ ToTheEnd)
<1>1. Inv /\ [Next]_vars => Inv'
  BY StartInv, WorkInv, StutterInv DEF Next
<1> QED BY <1>1, InitInv, PTL DEF Spec, Inv

THEOREM KeptHolds == Spec => Kept
<1>1. [Next]_vars =>
        [open # {} /\ open' = {} => over' \/ \A c \in Consumers : status'[c] # "running"]_vars
  BY DEF Next, Start, Work, vars
<1> QED BY <1>1, PTL DEF Spec, Kept
===============================================================================
