------------------------- MODULE TxPriorityQueueModel -------------------------
(***************************************************************************)
(* TxPriorityQueue of numbers in which the even ones come first.           *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Elements

VARIABLES queue, offered, taken, removed, last

PriorityQueue == INSTANCE TxPriorityQueue WITH Priority <- [e \in Elements |-> e % 2]

Spec == PriorityQueue!Spec

Inv == PriorityQueue!Inv
=============================================================================
