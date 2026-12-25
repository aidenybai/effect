---------------------------- MODULE LoggerBatched ----------------------------
(***************************************************************************)
(* Logger.batched. Entries are numbered in the order of the log calls. The *)
(* background fiber passes the buffer to `flush` once per window, and the  *)
(* close of the scope waits for a flush that runs and then flushes what is *)
(* left.                                                                   *)
(***************************************************************************)
EXTENDS Integers

VARIABLES
  logged,   \* the entries logged so far
  taken,    \* the entries passed to a flush
  flushed,  \* the entries whose flush is done; a flush runs while flushed < taken
  closing,  \* whether the scope closes
  upto,     \* the entries logged when it began to close
  drained,  \* whether the last flush has taken its entries
  closed    \* whether the scope is closed

vars == <<logged, taken, flushed, closing, upto, drained, closed>>

Init ==
  /\ logged = 0 /\ taken = 0 /\ flushed = 0 /\ upto = 0
  /\ closing = FALSE /\ drained = FALSE /\ closed = FALSE

Log ==
  /\ logged' = logged + 1
  /\ UNCHANGED <<taken, flushed, closing, upto, drained, closed>>

(* The end of a window. An empty window is skipped. *)
Window ==
  /\ ~closing /\ flushed = taken /\ taken < logged
  /\ taken' = logged
  /\ UNCHANGED <<logged, flushed, closing, upto, drained, closed>>

Flushed ==
  /\ flushed < taken
  /\ flushed' = taken
  /\ UNCHANGED <<logged, taken, closing, upto, drained, closed>>

(* The last flush starts at once when no other one runs. *)
Close ==
  /\ ~closing
  /\ closing' = TRUE
  /\ upto' = logged
  /\ \/ flushed = taken /\ taken' = logged /\ drained' = TRUE
     \/ UNCHANGED <<taken, drained>>
  /\ UNCHANGED <<logged, flushed, closed>>

Drain ==
  /\ closing /\ ~drained /\ flushed = taken
  /\ taken' = logged
  /\ drained' = TRUE
  /\ UNCHANGED <<logged, flushed, closing, upto, closed>>

Closed ==
  /\ drained /\ flushed = taken /\ ~closed
  /\ closed' = TRUE
  /\ UNCHANGED <<logged, taken, flushed, closing, upto, drained>>

Next == Log \/ Window \/ Flushed \/ Close \/ Drain \/ Closed

Spec == Init /\ [][Next]_vars
FairSpec == Spec /\ WF_vars(Flushed) /\ WF_vars(Drain) /\ WF_vars(Closed)

TypeOK ==
  /\ logged \in Nat /\ taken \in Nat /\ flushed \in Nat /\ upto \in Nat
  /\ closing \in BOOLEAN /\ drained \in BOOLEAN /\ closed \in BOOLEAN

InOrder == flushed <= taken /\ taken <= logged /\ upto <= logged

(* Everything logged before the scope began to close is flushed when it is closed. *)
NothingLeft == closed => upto <= flushed

Inv ==
  /\ TypeOK /\ InOrder /\ NothingLeft
  /\ drained => closing /\ upto <= taken
  /\ closed => drained

ScopeCloses == closing ~> closed
=============================================================================
