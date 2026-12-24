-------------------------------- MODULE Merge --------------------------------
(***************************************************************************)
(* Channel.merge and Stream.merge under every halt strategy.  A side hands *)
(* its elements over one at a time, because the queue between the sides    *)
(* and the consumer has no capacity.  offered[s] counts the elements that  *)
(* side s has produced, out is what the consumer has seen, and closed is   *)
(* the set of sides whose finalizer has run.                               *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS LeftLen, RightLen

ASSUME Constants == LeftLen \in Nat /\ RightLen \in Nat

Sides == {"left", "right"}

Len0 == [s \in Sides |-> IF s = "left" THEN LeftLen ELSE RightLen]

(* Needed[k] is the family of sets of sides whose end halts strategy k.    *)
Strategies == {"left", "right", "both", "either"}

Needed == [k \in Strategies \cup {"none"} |->
  CASE k = "none" -> {}
    [] k = "both" -> {Sides}
    [] k = "either" -> {{s} : s \in Sides}
    [] OTHER -> {{k}}]

VARIABLES strategy, offered, taken, out, closed, complete, interrupted, done

vars ==
  <<strategy, offered, taken, out, closed, complete, interrupted, done>>

Init ==
  /\ strategy = "none"
  /\ offered = [s \in Sides |-> 0]
  /\ taken = [s \in Sides |-> 0]
  /\ out = <<>>
  /\ closed = {}
  /\ complete = {}
  /\ interrupted = FALSE
  /\ done = FALSE

Halted == \E S \in Needed[strategy] : S \subseteq complete

Start(k) ==
  /\ strategy = "none"
  /\ strategy' = k
  /\ UNCHANGED <<offered, taken, out, closed, complete, interrupted, done>>

Offer(s) ==
  /\ strategy /= "none"
  /\ s \notin closed
  /\ offered[s] < Len0[s]
  /\ offered[s] = taken[s]
  /\ offered' = [offered EXCEPT ![s] = @ + 1]
  /\ UNCHANGED <<strategy, taken, out, closed, complete, interrupted, done>>

Take(s) ==
  /\ ~done
  /\ taken[s] < offered[s]
  /\ taken' = [taken EXCEPT ![s] = @ + 1]
  /\ out' = Append(out, <<s, taken[s] + 1>>)
  /\ UNCHANGED <<strategy, offered, closed, complete, interrupted, done>>

(* A waiting consumer gets an element in the step that produces it.        *)
HandOver(s) ==
  /\ strategy /= "none"
  /\ ~done
  /\ s \notin closed
  /\ offered[s] < Len0[s]
  /\ offered[s] = taken[s]
  /\ offered' = [offered EXCEPT ![s] = @ + 1]
  /\ taken' = [taken EXCEPT ![s] = @ + 1]
  /\ out' = Append(out, <<s, taken[s] + 1>>)
  /\ UNCHANGED <<strategy, closed, complete, interrupted, done>>

(* The sources of the sides C end by themselves.  Once the strategy halts   *)
(* the merge it closes the sides S that still run, and then it is done.    *)
(* A waiting consumer lets all of that happen in one step.                 *)
Settle(C, S, now) ==
  /\ strategy /= "none"
  /\ C \cap closed = {}
  /\ \A s \in C : taken[s] = Len0[s]
  /\ complete' = complete \cup C
  /\ closed' = closed \cup C \cup S
  /\ done' = (done \/ now)
  /\ UNCHANGED <<strategy, offered, taken, out, interrupted>>
  /\ (S /= {} \/ now) => (Halted' \/ interrupted)
  /\ now => closed' = Sides

(* An interrupt can close sides, and even the merge, in the same step.     *)
Interrupt(S, now) ==
  /\ ~done
  /\ interrupted' = TRUE
  /\ closed' = closed \cup S
  /\ now => closed' = Sides
  /\ done' = now
  /\ UNCHANGED <<strategy, offered, taken, out, complete>>

Next ==
  \/ \E k \in Strategies : Start(k)
  \/ \E s \in Sides : Offer(s) \/ Take(s) \/ HandOver(s)
  \/ \E C, S \in SUBSET Sides, now \in BOOLEAN : Settle(C, S, now)
  \/ \E S \in SUBSET Sides, now \in BOOLEAN : Interrupt(S, now)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ strategy \in Strategies \cup {"none"}
  /\ offered \in [Sides -> Nat]
  /\ taken \in [Sides -> Nat]
  /\ out \in Seq(Sides \X Nat)
  /\ closed \in SUBSET Sides
  /\ complete \in SUBSET Sides
  /\ interrupted \in BOOLEAN
  /\ done \in BOOLEAN

Counters ==
  \A s \in Sides :
    /\ taken[s] <= offered[s]
    /\ offered[s] <= taken[s] + 1
    /\ offered[s] <= Len0[s]
    /\ (s \in complete => taken[s] = Len0[s])

DoneInv == done => closed = Sides /\ (Halted \/ interrupted)

(* The elements shown from a side are exactly those taken from it.         *)
ShownInv ==
  /\ \A i \in 1..Len(out) : out[i][2] \in 1..taken[out[i][1]]
  /\ \A s \in Sides : \A n \in 1..taken[s] :
       \E i \in 1..Len(out) : out[i] = <<s, n>>

(* Elements of one side keep their order, and none is shown twice.         *)
Ordered == \A i, j \in 1..Len(out) :
  (i < j /\ out[i][1] = out[j][1]) => out[i][2] < out[j][2]

Inv == TypeOK /\ Counters /\ DoneInv /\ ShownInv /\ Ordered

Backpressure == \A s \in Sides : offered[s] - taken[s] \in {0, 1}

(* When the merge ends by itself, the sides that had to end are complete,  *)
(* and the consumer has seen everything they had.                          *)
NothingLost == (done /\ ~interrupted) =>
  \E S \in Needed[strategy] : \A s \in S : \A n \in 1..Len0[s] :
    \E i \in 1..Len(out) : out[i] = <<s, n>>

ClosedAtTheEnd == done => closed = Sides
==============================================================================
