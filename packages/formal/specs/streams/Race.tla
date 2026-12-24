---------------------------------- MODULE Race --------------------------------
(***************************************************************************)
(* Stream.race: the stream that emits first wins, the other one is closed, *)
(* and one that ends without an element leaves the race to the other one.  *)
(* One task of the scheduler can move both sides, so a step may do more    *)
(* than one of these things.                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences

Sides == {"left", "right"}

CONSTANT Most

VARIABLES
  phase,
  length,     (* how many elements each side has                           *)
  last,       (* how each side ends behind them                            *)
  winner,
  ended,      (* the sides that ended before there was a winner            *)
  out,
  closed      (* the sides whose finalizers have run                       *)

vars == <<phase, length, last, winner, ended, out, closed>>

Ends == {"succeeded", "failed"}

Init ==
  /\ phase = "idle"
  /\ length = [s \in Sides |-> 0]
  /\ last = [s \in Sides |-> "succeeded"]
  /\ winner = "none"
  /\ ended = {}
  /\ out = <<>>
  /\ closed = {}

(* The race fails when both sides ended and one of them failed.            *)
Result(w, e) ==
  IF w # "none" THEN last[w] ELSE IF \E s \in e : last[s] = "failed" THEN "failed" ELSE "succeeded"

Move(w, e, o, c, p) ==
  /\ winner # "none" => w = winner /\ e = ended
  /\ ended \subseteq e
  /\ \A s \in e : length[s] = 0
  /\ w # "none" => w \notin e /\ length[w] > 0
  /\ \/ o = out
     \/ w # "none" /\ Len(out) < length[w] /\ o = Append(out, <<w, Len(out) + 1>>)
  /\ closed \subseteq c
  /\ p = "running" => \A s \in c : s \in e \/ (w # "none" /\ s # w) \/ Len(o) = length[s]
  /\ p # "running" =>
       /\ p = Result(w, e)
       /\ c = Sides
       /\ IF w = "none" THEN e = Sides ELSE Len(o) = length[w]

Advance ==
  /\ phase = "running"
  /\ winner' \in Sides \cup {"none"}
  /\ ended' \in SUBSET Sides
  /\ closed' \in SUBSET Sides
  /\ phase' \in {"running", "succeeded", "failed"}
  /\ out' \in {out, Append(out, <<winner', Len(out) + 1>>)}
  /\ Move(winner', ended', out', closed', phase')
  /\ UNCHANGED <<length, last>>

Start ==
  /\ phase = "idle"
  /\ phase' = "running"
  /\ length' \in [Sides -> 0..Most]
  /\ last' \in [Sides -> Ends]
  /\ UNCHANGED <<winner, ended, out, closed>>

(* An interrupt closes both sides.                                         *)
Interrupt ==
  /\ phase = "running"
  /\ phase' = "interrupted"
  /\ closed' = Sides
  /\ UNCHANGED <<length, last, winner, ended, out>>

Next == Start \/ Advance \/ Interrupt

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ phase \in {"idle", "running", "succeeded", "failed", "interrupted"}
  /\ length \in [Sides -> Nat]
  /\ last \in [Sides -> Ends]
  /\ winner \in Sides \cup {"none"}
  /\ ended \in SUBSET Sides
  /\ out \in Seq(Sides \X Nat)
  /\ closed \in SUBSET Sides

(* The race shows the elements of the winner, all from the first one on.   *)
Mirrors == \A i \in 1..Len(out) : out[i] = <<winner, i>>

(* A side without elements never wins, and a winner is never closed early. *)
Fair ==
  /\ winner # "none" => length[winner] > 0
  /\ phase = "running" /\ winner \in closed => Len(out) = length[winner]

(* The race ends as the winner does.  Without one, no side had an element, *)
(* and it fails if a side failed.                                          *)
Ending == phase \in Ends =>
  /\ closed = Sides
  /\ IF winner # "none"
     THEN Len(out) = length[winner] /\ phase = last[winner]
     ELSE /\ \A s \in Sides : length[s] = 0
          /\ phase = "failed" <=> \E s \in Sides : last[s] = "failed"

Closes == phase = "interrupted" => closed = Sides
===============================================================================
