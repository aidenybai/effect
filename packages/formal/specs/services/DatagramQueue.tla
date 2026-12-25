---------------------------- MODULE DatagramQueue -----------------------------
(* The receive buffer of a datagram socket. Packets are numbered as they come *)
(* and the buffer always holds a run of them: `first` and the ones after it.  *)
EXTENDS Integers

CONSTANT Capacity

ASSUME Constants == Capacity \in Nat \ {0}

VARIABLES
  isSliding, \* whether a full buffer loses its oldest packet or the new one
  arrived,
  first,
  size,
  taken,     \* packets that a pull returned
  dropped,
  lost,      \* what was still in the buffer when the socket closed
  last,      \* the last one that a pull returned
  waiting,   \* pulls that wait
  hasFailed

vars == <<isSliding, arrived, first, size, taken, dropped, lost, last, waiting, hasFailed>>

Init ==
  /\ isSliding \in BOOLEAN
  /\ arrived = 0 /\ first = 1 /\ size = 0
  /\ taken = 0 /\ dropped = 0 /\ lost = 0 /\ last = 0
  /\ waiting = 0
  /\ hasFailed = FALSE

Wake ==
  /\ waiting > 0
  /\ waiting' = waiting - 1
  /\ taken' = taken + 1
  /\ last' = arrived + 1
  /\ first' = arrived + 2
  /\ UNCHANGED <<size, dropped>>

Store ==
  /\ waiting = 0 /\ size < Capacity
  /\ size' = size + 1
  /\ first' = IF size = 0 THEN arrived + 1 ELSE first
  /\ UNCHANGED <<waiting, taken, last, dropped>>

Overflow ==
  /\ waiting = 0 /\ size = Capacity
  /\ dropped' = dropped + 1
  /\ first' = IF isSliding THEN first + 1 ELSE first
  /\ UNCHANGED <<waiting, taken, last, size>>

Packet ==
  /\ ~hasFailed
  /\ arrived' = arrived + 1
  /\ Wake \/ Store \/ Overflow
  /\ UNCHANGED <<isSliding, lost, hasFailed>>

Take ==
  /\ size > 0
  /\ taken' = taken + size
  /\ last' = first + size - 1
  /\ first' = arrived + 1
  /\ size' = 0
  /\ UNCHANGED <<isSliding, lost, arrived, dropped, waiting, hasFailed>>

Wait ==
  /\ size = 0 /\ ~hasFailed
  /\ waiting' = waiting + 1
  /\ UNCHANGED <<isSliding, lost, arrived, first, size, taken, dropped, last, hasFailed>>

Cancel ==
  /\ waiting > 0
  /\ waiting' = waiting - 1
  /\ UNCHANGED <<isSliding, lost, arrived, first, size, taken, dropped, last, hasFailed>>

(* What came before an error can still be read. *)
Fail ==
  /\ ~hasFailed
  /\ hasFailed' = TRUE
  /\ waiting' = 0
  /\ UNCHANGED <<isSliding, lost, arrived, first, size, taken, dropped, last>>

Close ==
  /\ hasFailed' = TRUE
  /\ waiting' = 0
  /\ lost' = lost + size
  /\ size' = 0
  /\ first' = arrived + 1
  /\ UNCHANGED <<isSliding, arrived, taken, dropped, last>>

Next == Packet \/ Take \/ Wait \/ Cancel \/ Fail \/ Close

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(Packet)
-----------------------------------------------------------------------------
TypeOK ==
  /\ arrived \in Nat /\ first \in Nat /\ size \in 0..Capacity
  /\ taken \in Nat /\ dropped \in Nat /\ lost \in Nat /\ last \in Nat /\ waiting \in Nat
  /\ isSliding \in BOOLEAN /\ hasFailed \in BOOLEAN

Accounted == arrived = taken + size + dropped + lost

(* A pull gives newer packets than the pulls before it. *)
Ordered == last < first /\ first + size <= arrived + 1

(* A sliding buffer keeps the newest packets. *)
KeepsNewest == isSliding => first + size = arrived + 1

(* A dropping one only loses what comes when it is full. *)
KeepsOldest == size < Capacity => first + size = arrived + 1

NobodyWaits == waiting > 0 => size = 0 /\ ~hasFailed

Inv ==
  /\ TypeOK /\ Accounted /\ Ordered /\ KeepsNewest /\ KeepsOldest
  /\ NobodyWaits

Increasing == [][last' >= last]_vars

(* A pull that waits gets a packet unless it is given up or the socket fails. *)
Served ==
  \A n \in Nat : (waiting = n /\ n > 0) ~> waiting # n
-----------------------------------------------------------------------------
(* For the model checker *)
Bound == arrived <= 5 /\ waiting <= 2
=============================================================================
