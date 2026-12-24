--------------------------------- MODULE Latest -------------------------------
(***************************************************************************)
(* Stream.zipLatest.  It shows a pair for each element that arrives when   *)
(* the other side has one, and a side waits with its first element until   *)
(* then, so every element of both sides is in a pair.                      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANT Most

VARIABLES
  phase,
  left, right,  (* the number of elements of each side                     *)
  out,
  open          (* how many sides hold their resource                      *)

vars == <<phase, left, right, out, open>>

Init ==
  /\ phase = "idle"
  /\ left = 0
  /\ right = 0
  /\ out = <<>>
  /\ open = 0

Start ==
  /\ phase = "idle"
  /\ phase' = "running"
  /\ left' \in 0..Most
  /\ right' \in 0..Most
  /\ UNCHANGED <<out, open>>

Follows(pairs, pair) ==
  IF pairs = <<>>
  THEN pair = <<1, 1>>
  ELSE \/ pair = <<pairs[Len(pairs)][1] + 1, pairs[Len(pairs)][2]>>
       \/ pair = <<pairs[Len(pairs)][1], pairs[Len(pairs)][2] + 1>>

Shows(pairs, more) ==
  \E l \in 1..left, r \in 1..right :
    Follows(pairs, <<l, r>>) /\ more = Append(pairs, <<l, r>>)

(* A pair that came too early counts from when the one before it is shown, *)
(* so one task can add two.                                                *)
Show ==
  \/ Shows(out, out')
  \/ \E l \in 1..left, r \in 1..right :
       /\ Shows(out, Append(out, <<l, r>>))
       /\ Shows(Append(out, <<l, r>>), out')

IsComplete(all) ==
  IF left = 0 \/ right = 0
  THEN all = <<>>
  ELSE all # <<>> /\ all[Len(all)] = <<left, right>>

(* One task can show a pair, open or close a side and end the stream.      *)
Advance ==
  /\ phase = "running"
  /\ UNCHANGED <<left, right>>
  /\ UNCHANGED out \/ Show
  /\ open' \in 0..2
  /\ \/ UNCHANGED phase
     \/ phase' = "succeeded" /\ IsComplete(out') /\ open' = 0

Interrupt ==
  /\ phase = "running"
  /\ phase' = "interrupted"
  /\ open' = 0
  /\ UNCHANGED <<left, right, out>>

Next == Start \/ Advance \/ Interrupt

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ phase \in {"idle", "running", "succeeded", "interrupted"}
  /\ left \in Nat
  /\ right \in Nat
  /\ out \in Seq(Nat \X Nat)
  /\ open \in 0..2

(* From one pair to the next, one side moves on by one element.            *)
IsPath(pairs) ==
  /\ pairs # <<>> => pairs[1] = <<1, 1>>
  /\ \A i \in 1..(Len(pairs) - 1) :
       \/ pairs[i + 1] = <<pairs[i][1] + 1, pairs[i][2]>>
       \/ pairs[i + 1] = <<pairs[i][1], pairs[i][2] + 1>>

OneByOne == IsPath(out)

(* So the number of pairs tells how far both sides are.                    *)
IsCounted(pairs) == \A i \in 1..Len(pairs) : pairs[i][1] + pairs[i][2] = i + 1

Counted == IsCounted(out)

Complete == phase = "succeeded" => IsComplete(out)

Released == phase \in {"succeeded", "interrupted"} => open = 0

Total == phase = "succeeded" =>
  Len(out) = IF left = 0 \/ right = 0 THEN 0 ELSE left + right - 1
===============================================================================
