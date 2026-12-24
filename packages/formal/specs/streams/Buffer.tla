-------------------------------- MODULE Buffer --------------------------------
(***************************************************************************)
(* Stream.buffer with each strategy.  A producer pulls the source as fast  *)
(* as the strategy lets it, and a consumer takes any number of buffered    *)
(* elements at a time.  With "suspend", an offer to a full buffer waits,   *)
(* and it is then the last element of `queue`.  An offer wakes a waiting   *)
(* consumer at once, so one step can do both.                              *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS
  Elements,   (* the source produces 1..Elements                           *)
  Capacity

ASSUME Constants == Elements \in Nat /\ Capacity \in Nat \ {0}

Strategies == {"suspend", "dropping", "sliding"}

VARIABLES strategy, pulled, queue, out, closed, interrupted, done

vars == <<strategy, pulled, queue, out, closed, interrupted, done>>

Init ==
  /\ strategy = "none"
  /\ pulled = 0
  /\ queue = <<>>
  /\ out = <<>>
  /\ closed = FALSE
  /\ interrupted = FALSE
  /\ done = FALSE

(* The buffer behind an offer of x.                                        *)
Accept(x) ==
  IF strategy = "suspend" \/ Len(queue) < Capacity THEN Append(queue, x)
  ELSE IF strategy = "sliding" THEN Append(Tail(queue), x)
  ELSE queue

Take(q) == \E n \in 0..Len(q) :
  /\ out' = out \o SubSeq(q, 1, n)
  /\ queue' = SubSeq(q, n + 1, Len(q))

Start(s) ==
  /\ strategy = "none"
  /\ strategy' = s
  /\ UNCHANGED <<pulled, queue, out, closed, interrupted, done>>

Work ==
  /\ strategy /= "none"
  /\ ~interrupted
  /\ ~done
  /\ UNCHANGED <<strategy, interrupted>>
  /\ \/ /\ pulled' = pulled
        /\ Take(queue)
     \/ /\ pulled < Elements
        /\ strategy = "suspend" => Len(queue) <= Capacity
        /\ pulled' = pulled + 1
        /\ Take(Accept(pulled + 1))
  /\ closed' \in {closed, TRUE}
  /\ closed' => pulled' = Elements
  /\ done' \in BOOLEAN
  /\ done' => closed' /\ queue' = <<>>

(* The fiber may end at once, or in a later step.                          *)
Interrupt ==
  /\ strategy /= "none"
  /\ ~done
  /\ interrupted' = TRUE
  /\ closed' \in {closed, TRUE}
  /\ done' \in BOOLEAN
  /\ done' => closed'
  /\ UNCHANGED <<strategy, pulled, queue, out>>

Next == (\E s \in Strategies : Start(s)) \/ Work \/ Interrupt

Spec == Init /\ [][Next]_vars

(* What the consumer has seen and will see, if nothing more is lost.       *)
Kept == out \o queue

TypeOK ==
  /\ strategy \in Strategies \cup {"none"}
  /\ pulled \in 0..Elements
  /\ queue \in Seq(Nat)
  /\ out \in Seq(Nat)
  /\ closed \in BOOLEAN
  /\ interrupted \in BOOLEAN
  /\ done \in BOOLEAN

Bounded ==
  /\ strategy = "none" => pulled = 0 /\ queue = <<>>
  /\ Len(queue) <= Capacity + (IF strategy = "suspend" THEN 1 ELSE 0)

(* Every strategy keeps the order, and none shows an element twice.        *)
Ordered ==
  /\ \A i \in 1..Len(Kept) : Kept[i] \in 1..pulled
  /\ \A i, j \in 1..Len(Kept) : i < j => Kept[i] < Kept[j]

SuspendKeepsAll == strategy = "suspend" =>
  /\ Len(Kept) = pulled
  /\ \A i \in 1..pulled : Kept[i] = i

(* A buffer that drops still has the first elements.                       *)
DroppingKeepsTheFirst == strategy = "dropping" =>
  \A x \in 1..pulled : x <= Capacity => x <= Len(Kept) /\ Kept[x] = x

(* A buffer that slides always has the last ones: the i-th from the end is *)
(* the i-th from the end of the source.                                    *)
SlidingKeepsTheLast == strategy = "sliding" =>
  \A x \in 0..(pulled - 1) : x < Capacity =>
    x < Len(Kept) /\ Kept[Len(Kept) - x] = pulled - x

DoneInv == done => closed /\ (~interrupted => pulled = Elements /\ queue = <<>>)

ClosedInv == closed => interrupted \/ pulled = Elements

Inv ==
  /\ TypeOK
  /\ Bounded
  /\ Ordered
  /\ SuspendKeepsAll
  /\ DroppingKeepsTheFirst
  /\ SlidingKeepsTheLast
  /\ ClosedInv
  /\ DoneInv

(* With "suspend", the source is at most one element ahead of the buffer.  *)
Backpressure == strategy = "suspend" => pulled - Len(out) <= Capacity + 1

(* What the consumer has seen when the stream ends by itself.              *)
Delivered == (done /\ ~interrupted) =>
  /\ strategy = "suspend" => Len(out) = Elements /\ \A i \in 1..Elements : out[i] = i
  /\ strategy = "dropping" => \A x \in 1..Elements : x <= Capacity => out[x] = x
  /\ strategy = "sliding" => \A x \in 0..(Elements - 1) : x < Capacity =>
       out[Len(out) - x] = Elements - x
===============================================================================
