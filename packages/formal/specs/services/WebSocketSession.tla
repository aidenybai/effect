--------------------------- MODULE WebSocketSession ---------------------------
(* A socket over web sockets that connects again and again. A reader has one  *)
(* connection and stops it when too much waits to be read. Writes wait for a  *)
(* connection. Messages and writes are counted.                               *)
EXTENDS Integers

CONSTANT HighWaterMark

ASSUME Constants == HighWaterMark \in Nat \ {0}

VARIABLES
  isReleased,  \* whether nobody holds a connection
  isConnected,
  hasEnded,    \* whether the connection is gone, or never came about
  isPaused,
  arrived,     \* messages of this connection
  taken,       \* the ones of them that a pull returned
  isPulling,   \* whether a pull waits
  queued,      \* writes that wait for a connection
  written

reading == <<arrived, taken, isPulling>>
writing == <<queued, written>>
vars == <<isReleased, isConnected, hasEnded, isPaused, reading, writing>>

Init ==
  /\ isReleased = TRUE /\ isConnected = FALSE
  /\ hasEnded = FALSE /\ isPaused = FALSE
  /\ arrived = 0 /\ taken = 0 /\ isPulling = FALSE
  /\ queued = 0 /\ written = 0

Start ==
  /\ isReleased
  /\ isReleased' = FALSE
  /\ hasEnded' = FALSE
  /\ arrived' = 0 /\ taken' = 0
  /\ UNCHANGED <<isConnected, isPaused, isPulling, writing>>

Connect ==
  /\ ~isReleased /\ ~isConnected
  /\ isConnected' = TRUE
  /\ written' = written + queued
  /\ queued' = 0
  /\ UNCHANGED <<isReleased, hasEnded, isPaused, reading>>

Message ==
  /\ ~isReleased /\ ~hasEnded /\ ~isPaused
  /\ arrived' = arrived + 1
  /\ IF isPulling
     THEN taken' = arrived + 1 /\ isPulling' = FALSE /\ UNCHANGED isPaused
     ELSE isPaused' = (arrived + 1 - taken >= HighWaterMark) /\ UNCHANGED <<taken, isPulling>>
  /\ UNCHANGED <<isReleased, isConnected, hasEnded, writing>>

(* What came before the end can still be read. *)
Pull ==
  /\ isConnected /\ ~isPulling
  /\ \/ /\ taken < arrived
        /\ taken' = arrived
        /\ isPaused' = (isPaused /\ hasEnded)
        /\ UNCHANGED isPulling
     \/ /\ taken = arrived /\ ~hasEnded
        /\ isPulling' = TRUE
        /\ UNCHANGED <<taken, isPaused>>
  /\ UNCHANGED <<isReleased, isConnected, hasEnded, arrived, writing>>

CancelPull ==
  /\ isPulling
  /\ isPulling' = FALSE
  /\ UNCHANGED <<isReleased, isConnected, hasEnded, isPaused, arrived, taken, writing>>

End ==
  /\ ~isReleased /\ ~hasEnded
  /\ hasEnded' = TRUE
  /\ isPulling' = FALSE
  /\ UNCHANGED <<isReleased, isConnected, isPaused, arrived, taken, writing>>

Release ==
  /\ ~isReleased
  /\ isReleased' = TRUE /\ isConnected' = FALSE /\ hasEnded' = TRUE
  /\ isPaused' = FALSE
  /\ isPulling' = FALSE
  /\ UNCHANGED <<arrived, taken, writing>>

Write ==
  /\ IF isConnected
     THEN written' = written + 1 /\ UNCHANGED queued
     ELSE queued' = queued + 1 /\ UNCHANGED written
  /\ UNCHANGED <<isReleased, isConnected, hasEnded, isPaused, reading>>

Next ==
  \/ Start \/ Connect \/ Message \/ Pull \/ CancelPull \/ End \/ Release
  \/ Write

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(End)
-----------------------------------------------------------------------------
TypeOK ==
  /\ isReleased \in BOOLEAN /\ isConnected \in BOOLEAN
  /\ hasEnded \in BOOLEAN /\ isPaused \in BOOLEAN /\ isPulling \in BOOLEAN
  /\ arrived \in Nat /\ taken \in Nat /\ queued \in Nat /\ written \in Nat

(* No more waits to be read than allowed. *)
Bounded == taken <= arrived /\ arrived - taken <= HighWaterMark

(* A connection only rests while its reader is behind. *)
PausedWhenFull ==
  ~isReleased /\ ~hasEnded => (isPaused <=> arrived - taken = HighWaterMark)

PullsWhenEmpty == isPulling => isConnected /\ ~hasEnded /\ taken = arrived

(* A write only waits while there is no connection. *)
WritesAtOnce == isConnected => queued = 0 /\ ~isReleased

NothingHeld == isReleased => ~isPaused

Inv ==
  /\ TypeOK /\ Bounded /\ PausedWhenFull /\ PullsWhenEmpty /\ WritesAtOnce
  /\ NothingHeld

PullEnds == isPulling ~> ~isPulling
-----------------------------------------------------------------------------
(* For the model checker *)
Bound == arrived <= 4 /\ queued + written <= 3
=============================================================================
