--------------------------------- MODULE Switch -------------------------------
(***************************************************************************)
(* Stream.switchMap: each element of an outer stream starts a child, which *)
(* first ends the child before it.  Elements of an older child that are    *)
(* already in the buffer still reach the consumer, but none after one of a *)
(* newer child.                                                            *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS
  Children,   (* the number of elements of the outer stream                *)
  Length      (* the number of elements of each child                      *)

ASSUME Constants == Children \in Nat \ {0} /\ Length \in Nat \ {0}

Ids == 1..Children

VARIABLES
  current,    (* the newest child that has started, or 0                   *)
  running,    (* whether it still runs                                     *)
  pulled,     (* the number of elements each child has produced            *)
  taken,      (* the number of those the consumer has seen                 *)
  out,        (* what the consumer has seen                                *)
  done

vars == <<current, running, pulled, taken, out, done>>

Init ==
  /\ current = 0
  /\ running = FALSE
  /\ pulled = [i \in Ids |-> 0]
  /\ taken = [i \in Ids |-> 0]
  /\ out = <<>>
  /\ done = FALSE

(* The child of an outer element can be replaced before it starts.         *)
Switch ==
  /\ current' \in (current + 1)..Children
  /\ running' = TRUE
  /\ UNCHANGED <<pulled, taken, out, done>>

(* The last child ends only behind its last element.                       *)
ChildStep ==
  \/ UNCHANGED pulled
  \/ /\ running
     /\ pulled[current] < Length
     /\ pulled' = [pulled EXCEPT ![current] = @ + 1]

ConsumerStep ==
  \/ UNCHANGED <<taken, out>>
  \/ \E i \in Ids :
       /\ taken[i] < pulled'[i]
       /\ \A j \in Ids : j > i => taken[j] = 0
       /\ taken' = [taken EXCEPT ![i] = @ + 1]
       /\ out' = Append(out, <<i, taken[i] + 1>>)

Work ==
  /\ ~done
  /\ UNCHANGED current
  /\ ChildStep
  /\ ConsumerStep
  /\ running' \in {running, FALSE}
  /\ running /\ ~running' /\ current = Children => pulled'[current] = Length
  /\ done' \in BOOLEAN
  /\ done' => /\ current = Children
              /\ ~running'
              /\ taken'[Children] = pulled'[Children]

Next == Switch \/ Work

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ current \in 0..Children
  /\ running \in BOOLEAN
  /\ pulled \in [Ids -> 0..Length]
  /\ taken \in [Ids -> 0..Length]
  /\ out \in Seq(Ids \X (1..Length))
  /\ done \in BOOLEAN

Counters ==
  /\ running => current > 0
  /\ \A i \in Ids : /\ taken[i] <= pulled[i]
                    /\ i > current => pulled[i] = 0
  /\ current = Children /\ ~running => pulled[Children] = Length

(* The consumer sees the first elements of each child.                     *)
ShownInv ==
  /\ \A j \in 1..Len(out) : out[j][2] <= taken[out[j][1]]
  /\ \A i \in Ids : \A n \in 1..taken[i] :
       \E j \in 1..Len(out) : out[j] = <<i, n>>

(* The elements of one child keep their order, and none is shown twice.    *)
Ordered == \A i, j \in 1..Len(out) :
  (i < j /\ out[i][1] = out[j][1]) => out[i][2] < out[j][2]

NoneAfterANewer == \A i, j \in 1..Len(out) : i < j => out[i][1] <= out[j][1]

DoneInv == done => current = Children /\ ~running /\ taken[Children] = Length

Inv ==
  /\ TypeOK
  /\ Counters
  /\ ShownInv
  /\ Ordered
  /\ NoneAfterANewer
  /\ DoneInv

(* Nothing replaces the last child, so the consumer sees all of it.        *)
LastIsComplete == done =>
  \A n \in 1..Length : \E j \in 1..Len(out) : out[j] = <<Children, n>>
===============================================================================
