--------------------------------- MODULE Pool ---------------------------------
(***************************************************************************)
(* The concurrent operators that run at most Limit children of an outer    *)
(* stream at a time: Stream.flatMap with concurrency, whose child is a     *)
(* stream, and Stream.mapEffect, ordered or not, whose child is an effect  *)
(* and so a stream of one element.  The outer loop, a child and the        *)
(* consumer are three processes.  Waking one another is synchronous, so    *)
(* one step can move all three.                                            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
  Children,   (* the number of elements of the outer stream                *)
  Length,     (* the number of elements of each child, at most             *)
  Limit,      (* the option concurrency                                    *)
  Buffer      (* the option bufferSize                                     *)

ASSUME Constants ==
  /\ Children \in Nat /\ Length \in Nat
  /\ Limit \in Nat \ {0} /\ Buffer \in Nat

Kinds == {"flatMap", "unordered", "ordered"}

Ids == 1..Children

VARIABLES
  kind,
  size,        (* the length of each child, chosen at the start            *)
  outer,       (* the number of children the outer stream has produced     *)
  begun,       (* the children that have started                           *)
  ended,       (* the children whose finalizers have run                   *)
  pulled,      (* the number of elements each child has produced           *)
  taken,       (* the number of those the consumer has seen                *)
  ahead,       (* the number of all elements on their way                  *)
  out,         (* what the consumer has seen                               *)
  interrupted,
  done

vars == <<kind, size, outer, begun, ended, pulled, taken, ahead, out, interrupted, done>>

Running == begun \ ended

(* mapEffect has no buffer: a result waits in its child.                   *)
Room == IF kind = "flatMap" THEN Buffer ELSE 0

Init ==
  /\ kind = "none"
  /\ size = [i \in Ids |-> 0]
  /\ outer = 0
  /\ begun = {}
  /\ ended = {}
  /\ pulled = [i \in Ids |-> 0]
  /\ taken = [i \in Ids |-> 0]
  /\ ahead = 0
  /\ out = <<>>
  /\ interrupted = FALSE
  /\ done = FALSE

(* Child i produces its next element, ends behind its last one, or both.   *)
ChildStep ==
  \/ UNCHANGED <<ended, pulled>>
  \/ \E i \in Ids \ ended :
       /\ ended' \in {ended, ended \cup {i}}
       /\ \/ UNCHANGED pulled
          \/ pulled[i] < size[i] /\ pulled' = [pulled EXCEPT ![i] = @ + 1]
       /\ i \in ended' => pulled'[i] = size[i]

ConsumerStep ==
  \/ UNCHANGED <<taken, out>> /\ ahead' = ahead + (IF pulled' = pulled THEN 0 ELSE 1)
  \/ \E i \in Ids :
       /\ taken[i] < pulled'[i]
       /\ kind = "ordered" => i = Len(out) + 1
       /\ taken' = [taken EXCEPT ![i] = @ + 1]
       /\ out' = Append(out, <<i, taken[i] + 1>>)
       /\ ahead' = ahead + (IF pulled' = pulled THEN 0 ELSE 1) - 1

(* The outer loop asks for one child more than may run, and starts those   *)
(* that may.  A child can produce its first element at once.               *)
OuterStep ==
  /\ outer' \in outer..Children
  /\ outer' > outer => outer' <= Cardinality(ended') + Limit + 1
  /\ begun' \in SUBSET (1..outer')
  /\ begun \subseteq begun'
  /\ begun' /= begun => Cardinality(begun' \ ended') <= Limit
  /\ \A i \in Ids \ begun' : i \notin ended' /\ pulled'[i] = pulled[i]

Start(k, s) ==
  /\ kind = "none"
  /\ kind' = k
  /\ size' = s
  /\ k /= "flatMap" => \A i \in Ids : s[i] = 1
  /\ UNCHANGED <<ended, pulled, taken, ahead, out, interrupted, done>>
  /\ OuterStep

(* The end reaches the consumer when nothing is left to run or to take.    *)
Work ==
  /\ kind /= "none"
  /\ ~interrupted
  /\ ~done
  /\ ChildStep
  /\ ConsumerStep
  /\ ahead' > ahead => ahead' <= Room + Limit
  /\ OuterStep
  /\ done' \in BOOLEAN
  /\ done' => /\ outer' = Children
              /\ ended' = Ids
              /\ \A i \in Ids : taken'[i] = size[i]
  /\ UNCHANGED <<kind, size, interrupted>>

(* An interrupt ends the running children without their elements.  It may  *)
(* do so at once, or in later steps.                                       *)
Interrupt ==
  /\ kind /= "none"
  /\ ~done
  /\ interrupted' = TRUE
  /\ ended' \in SUBSET begun
  /\ ended \subseteq ended'
  /\ done' \in BOOLEAN
  /\ done' => begun \subseteq ended'
  /\ UNCHANGED <<kind, size, outer, begun, pulled, taken, ahead, out>>

Next ==
  \/ \E k \in Kinds, s \in [Ids -> 0..Length] : Start(k, s)
  \/ Work
  \/ Interrupt

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ kind \in Kinds \cup {"none"}
  /\ size \in [Ids -> 0..Length]
  /\ outer \in 0..Children
  /\ begun \in SUBSET Ids
  /\ ended \in SUBSET begun
  /\ pulled \in [Ids -> Nat]
  /\ taken \in [Ids -> Nat]
  /\ ahead \in Int
  /\ out \in Seq(Ids \X Nat)
  /\ interrupted \in BOOLEAN
  /\ done \in BOOLEAN

Counters ==
  \A i \in Ids :
    /\ taken[i] <= pulled[i]
    /\ pulled[i] <= size[i]
    /\ i \notin begun => pulled[i] = 0
    /\ ~interrupted /\ i \in ended => pulled[i] = size[i]
    /\ kind \in {"ordered", "unordered"} => size[i] = 1
    /\ kind = "none" => size[i] = 0 /\ i \notin begun

(* The elements shown from a child are exactly those taken from it.        *)
ShownInv ==
  /\ \A j \in 1..Len(out) : out[j][2] \in 1..taken[out[j][1]]
  /\ \A i \in Ids : \A n \in 1..taken[i] :
       \E j \in 1..Len(out) : out[j] = <<i, n>>

(* The elements of one child keep their order, and none is shown twice.    *)
Ordered == \A i, j \in 1..Len(out) :
  (i < j /\ out[i][1] = out[j][1]) => out[i][2] < out[j][2]

InputOrder == kind = "ordered" => \A j \in 1..Len(out) : out[j][1] = j

NeverAboveTheLimit == Cardinality(Running) <= Limit

Backpressure == ahead <= Room + Limit

DoneInv == done =>
  /\ kind /= "none"
  /\ Running = {}
  /\ ~interrupted => /\ ended = Ids
                     /\ \A i \in Ids : taken[i] = size[i]

Inv ==
  /\ TypeOK
  /\ Counters
  /\ ShownInv
  /\ Ordered
  /\ InputOrder
  /\ NeverAboveTheLimit
  /\ Backpressure
  /\ DoneInv

(* When the stream ends by itself, the consumer has seen every element.    *)
NothingLost == (done /\ ~interrupted) =>
  \A i \in Ids : \A n \in 1..size[i] : \E j \in 1..Len(out) : out[j] = <<i, n>>
===============================================================================
