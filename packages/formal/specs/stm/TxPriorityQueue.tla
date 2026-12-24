---------------------------- MODULE TxPriorityQueue ----------------------------
(***************************************************************************)
(* TxPriorityQueue, where each operation is one transaction.  offered,     *)
(* taken and removed are history, and last holds the element that the last *)
(* take returned, until the next offer.  Which one of several elements of  *)
(* the same priority a take returns is open: the documentation promises    *)
(* the smallest element only.                                              *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Elements, Priority

ASSUME PriorityType == Priority \in [Elements -> Int]

VARIABLES queue, offered, taken, removed, last

vars == <<queue, offered, taken, removed, last>>

Init ==
  /\ queue = {}
  /\ offered = {}
  /\ taken = {}
  /\ removed = {}
  /\ last = {}

(* offer and offerAll. *)
Offer(S) ==
  /\ S # {}
  /\ S \cap offered = {}
  /\ queue' = queue \cup S
  /\ offered' = offered \cup S
  /\ last' = {}
  /\ UNCHANGED <<taken, removed>>

IsSmallest(e) == e \in queue /\ \A other \in queue : Priority[e] <= Priority[other]

Take(e) ==
  /\ IsSmallest(e)
  /\ queue' = queue \ {e}
  /\ taken' = taken \cup {e}
  /\ last' = {e}
  /\ UNCHANGED <<offered, removed>>

(* removeIf and retainIf. *)
Remove(S) ==
  /\ queue' = queue \ S
  /\ removed' = removed \cup (queue \cap S)
  /\ UNCHANGED <<offered, taken, last>>

Next ==
  \/ \E S \in SUBSET Elements : Offer(S) \/ Remove(S)
  \/ \E e \in Elements : Take(e)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ queue \subseteq Elements
  /\ offered \subseteq Elements
  /\ taken \subseteq Elements
  /\ removed \subseteq Elements
  /\ last \subseteq taken

(* Every offered element is in the queue, was taken or was removed, and     *)
(* only one of these.                                                       *)
Conserves ==
  /\ offered = queue \cup taken \cup removed
  /\ queue \cap taken = {}
  /\ queue \cap removed = {}
  /\ taken \cap removed = {}

(* Takes without an offer between them return the elements in order. *)
InOrder == \A e \in last : \A other \in queue : Priority[e] <= Priority[other]

Inv == TypeOK /\ Conserves /\ InOrder

TakesSmallest ==
  [][\A e \in Elements : e \in taken' \ taken => IsSmallest(e)]_vars

(* An element is taken once. *)
TakesOnce == [][taken \subseteq taken' /\ taken' \cap queue' = {}]_vars
=============================================================================
