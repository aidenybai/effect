--------------------------------- MODULE Split --------------------------------
(***************************************************************************)
(* Stream.partition: one producer pulls the source in chunks of at most    *)
(* Chunk elements, and puts each element in the buffer of its side.  Two   *)
(* consumers empty the buffers.  The producer waits until it has room for  *)
(* a whole chunk before it pulls the next one, so the side with the slower *)
(* consumer holds back the other one.                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
  Elements,   (* the source produces 1..Elements                           *)
  Chunk,
  Capacity

ASSUME Constants == Elements \in Nat /\ Chunk \in Nat /\ Capacity \in Nat

Sides == 1..2

VARIABLES sides, pulled, out, closed, done

vars == <<sides, pulled, out, closed, done>>

Shown(s) == {out[s][i] : i \in 1..Len(out[s])}

(* The elements of a side that the source has produced and its consumer    *)
(* hasn't seen.                                                            *)
Waiting(s) == {x \in 1..pulled : sides[x] = s} \ Shown(s)

Init ==
  /\ sides = [x \in 1..Elements |-> 0]
  /\ pulled = 0
  /\ out = [s \in Sides |-> <<>>]
  /\ closed = FALSE
  /\ done = FALSE

Start(f) ==
  /\ sides = [x \in 1..Elements |-> 0]
  /\ sides' = f
  /\ UNCHANGED <<pulled, out, closed, done>>

Produce ==
  \/ pulled' = pulled
  \/ /\ pulled' \in (pulled + 1)..(pulled + Chunk)
     /\ pulled' <= Elements
     /\ \A s \in Sides : Cardinality(Waiting(s)) <= Capacity

(* Consumer s sees nothing, or its next element.                           *)
Consume(s) ==
  \/ out'[s] = out[s]
  \/ \E x \in 1..pulled' :
       /\ sides[x] = s
       /\ x \notin Shown(s)
       /\ \A y \in 1..(x - 1) : sides[y] = s => y \in Shown(s)
       /\ out'[s] = Append(out[s], x)

Work ==
  /\ sides /= [x \in 1..Elements |-> 0]
  /\ ~done
  /\ UNCHANGED sides
  /\ Produce
  /\ out' \in [Sides -> {out[1], out[2]} \cup
       {Append(out[s], x) : s \in Sides, x \in 1..pulled'}]
  /\ \A s \in Sides : Consume(s)
  /\ closed' \in {closed, TRUE}
  /\ closed' => pulled' = Elements
  /\ done' \in BOOLEAN
  /\ done' => closed' /\ \A s \in Sides : Waiting(s)' = {}

Next == (\E f \in [1..Elements -> Sides] : Start(f)) \/ Work

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ sides \in [1..Elements -> 0..2]
  /\ pulled \in 0..Elements
  /\ out \in [Sides -> Seq(1..Elements)]
  /\ closed \in BOOLEAN
  /\ done \in BOOLEAN

NotStarted == sides = [x \in 1..Elements |-> 0] =>
  pulled = 0 /\ ~closed /\ ~done /\ \A s \in Sides : out[s] = <<>>

(* An element goes to its own side, so no other consumer can see it.       *)
RightSide == \A s \in Sides : \A i \in 1..Len(out[s]) :
  out[s][i] <= pulled /\ sides[out[s][i]] = s

(* Each side keeps the order, and shows no element twice.                  *)
Ordered == \A s \in Sides : \A i, j \in 1..Len(out[s]) : i < j => out[s][i] < out[s][j]

NoGap == \A s \in Sides : \A x \in Shown(s) : \A y \in 1..(x - 1) :
  sides[y] = s => y \in Shown(s)

Backpressure == \A s \in Sides : Cardinality(Waiting(s)) <= Capacity + Chunk

DoneInv == done => pulled = Elements /\ \A s \in Sides : Waiting(s) = {}

ClosedInv == closed => pulled = Elements

Inv ==
  /\ TypeOK
  /\ NotStarted
  /\ RightSide
  /\ Ordered
  /\ NoGap
  /\ Backpressure
  /\ ClosedInv
  /\ DoneInv

NothingLost == done => \A x \in 1..Elements : sides[x] \in Sides => x \in Shown(sides[x])
===============================================================================
