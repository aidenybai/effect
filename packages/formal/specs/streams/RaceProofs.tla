------------------------------ MODULE RaceProofs -----------------------------
EXTENDS Race, TLAPS

Waiting == phase = "idle" => winner = "none" /\ ended = {} /\ out = <<>> /\ closed = {}

NoWinner == winner = "none" => out = <<>>

Within == winner # "none" => Len(out) <= length[winner] /\ winner \notin ended

Empty == \A s \in ended : length[s] = 0

Inv ==
  TypeOK /\ Waiting /\ NoWinner /\ Within /\ Empty /\ Mirrors /\ Fair /\ Ending /\ Closes

LEMMA InitInv == Init => Inv
BY DEF Init, Inv, TypeOK, Waiting, NoWinner, Within, Empty, Mirrors, Fair, Ending, Closes, Ends, Sides

LEMMA StartInv ==
  ASSUME Most \in Nat, Inv, Start
  PROVE  Inv'
<1>1. /\ winner = "none" /\ ended = {} /\ out = <<>> /\ closed = {} /\ phase' = "running"
      /\ UNCHANGED <<winner, ended, out, closed>>
      /\ length' \in [Sides -> Nat] /\ last' \in [Sides -> Ends]
  BY DEF Start, Inv, Waiting
<1> QED BY <1>1 DEF Inv, TypeOK, Waiting, NoWinner, Within, Empty, Mirrors, Fair, Ending, Closes, Ends

LEMMA AdvanceInv ==
  ASSUME Inv, Advance
  PROVE  Inv'
<1>1. /\ phase = "running" /\ UNCHANGED <<length, last>>
      /\ winner' \in Sides \cup {"none"} /\ ended' \in SUBSET Sides /\ closed' \in SUBSET Sides
      /\ phase' \in {"running", "succeeded", "failed"}
      /\ Move(winner', ended', out', closed', phase')
  BY DEF Advance
<1>2. /\ out \in Seq(Sides \X Nat) /\ Len(out) \in Nat /\ length \in [Sides -> Nat]
      /\ last \in [Sides -> Ends] /\ "none" \notin Sides /\ winner \in Sides \cup {"none"}
  BY DEF Inv, TypeOK, Sides
<1>3. /\ winner # "none" => winner' = winner
      /\ winner = "none" => out = <<>> /\ Len(out) = 0
  BY <1>1 DEF Move, Inv, NoWinner
<1>4. out' \in Seq(Sides \X Nat) /\ Mirrors' /\ NoWinner' /\ Within'
  <2>1. CASE out' = out
    <3>1. Mirrors' /\ NoWinner'
      BY <1>2, <1>3, <2>1 DEF Inv, Mirrors, NoWinner
    <3>2. Within'
      BY <1>1, <1>2, <1>3, <2>1 DEF Inv, Within, Move
    <3> QED BY <1>2, <2>1, <3>1, <3>2
  <2>2. CASE /\ winner' # "none" /\ Len(out) < length[winner']
             /\ out' = Append(out, <<winner', Len(out) + 1>>)
    <3>1. /\ out' \in Seq(Sides \X Nat) /\ Len(out') = Len(out) + 1
          /\ out'[Len(out) + 1] = <<winner', Len(out) + 1>>
          /\ \A i \in 1..Len(out) : out'[i] = out[i]
          /\ \A i \in 1..Len(out') : i \in 1..Len(out) \/ i = Len(out) + 1
      BY <1>1, <1>2, <2>2
    <3>2. Mirrors'
      BY <1>2, <1>3, <3>1 DEF Inv, Mirrors
    <3>3. NoWinner' /\ Within'
      BY <1>1, <1>2, <2>2, <3>1 DEF NoWinner, Within, Move
    <3> QED BY <3>1, <3>2, <3>3
  <2> QED BY <1>1, <2>1, <2>2 DEF Move
<1>5. TypeOK' /\ Waiting' /\ Closes' /\ Empty'
  BY <1>1, <1>2, <1>4 DEF TypeOK, Waiting, Closes, Empty, Move
<1>6. Fair'
  BY <1>1, <1>2 DEF Fair, Move
<1>7. Ending'
  <2> SUFFICES ASSUME phase' \in Ends
               PROVE  /\ closed' = Sides
                      /\ IF winner' # "none"
                         THEN Len(out') = length[winner'] /\ phase' = last[winner']
                         ELSE /\ \A s \in Sides : length[s] = 0
                              /\ phase' = "failed" <=> \E s \in Sides : last[s] = "failed"
    BY <1>1 DEF Ending
  <2> QED BY <1>1 DEF Move, Result, Ends
<1> QED BY <1>4, <1>5, <1>6, <1>7 DEF Inv

LEMMA OtherInv ==
  ASSUME Inv, Interrupt \/ UNCHANGED vars
  PROVE  Inv'
BY DEF Interrupt, vars, Inv, TypeOK, Waiting, NoWinner, Within, Empty, Mirrors, Fair, Ending, Closes, Ends

THEOREM Safety ==
  ASSUME Most \in Nat
  PROVE  Spec => [](TypeOK /\ Mirrors /\ Fair /\ Ending /\ Closes)
<1>1. Inv /\ [Next]_vars => Inv'
  BY StartInv, AdvanceInv, OtherInv DEF Next
<1>2. Inv => TypeOK /\ Mirrors /\ Fair /\ Ending /\ Closes
  BY DEF Inv
<1> QED BY <1>1, <1>2, InitInv, PTL DEF Spec
===============================================================================
