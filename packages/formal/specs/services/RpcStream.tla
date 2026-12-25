------------------------------ MODULE RpcStream -------------------------------
(* A streaming RPC. The server sends a chunk and waits for its Ack. The      *)
(* client acknowledges a chunk when it is in the buffer of the reader, and   *)
(* sends an Interrupt when the reader goes away.                             *)
EXTENDS Integers

CONSTANTS
  Count,    \* the chunks of the stream
  Capacity  \* the size of the buffer

ASSUME Sizes == Count \in Nat /\ Capacity \in Nat \ {0}

VARIABLES
  server,       \* "ready", "waiting" for an Ack, "stopping" or "done"
  sent,         \* the chunks sent so far
  isChunkDown,  \* the last chunk is on its way to the client
  exits,        \* the Exits on their way to the client
  isAckUp,
  isInterruptUp,
  client,       \* "open", "ended" by an Exit, or "cancelled"
  isHeld,       \* a chunk has arrived but there is no room for it
  buffered,
  taken

vars == <<server, sent, isChunkDown, exits, isAckUp, isInterruptUp, client, isHeld, buffered, taken>>

Init ==
  /\ server = "ready"
  /\ sent = 0
  /\ isChunkDown = FALSE
  /\ exits = 0
  /\ isAckUp = FALSE
  /\ isInterruptUp = FALSE
  /\ client = "open"
  /\ isHeld = FALSE
  /\ buffered = 0
  /\ taken = 0

Send ==
  /\ server = "ready"
  /\ sent < Count
  /\ server' = "waiting"
  /\ sent' = sent + 1
  /\ isChunkDown' = TRUE
  /\ UNCHANGED <<exits, isAckUp, isInterruptUp, client, isHeld, buffered, taken>>

(* The end of the stream, or of its interruption. *)
Finish ==
  /\ \/ server = "ready" /\ sent = Count
     \/ server = "stopping"
  /\ server' = "done"
  /\ exits' = exits + 1
  /\ UNCHANGED <<sent, isChunkDown, isAckUp, isInterruptUp, client, isHeld, buffered, taken>>

ReceiveAck ==
  /\ isAckUp
  /\ isAckUp' = FALSE
  /\ server' = IF server = "waiting" THEN "ready" ELSE server
  /\ UNCHANGED <<sent, isChunkDown, exits, isInterruptUp, client, isHeld, buffered, taken>>

(* Messages keep their order, and an Ack never follows an Interrupt. A stream *)
(* that has ended answers with an Exit again.                                 *)
ReceiveInterrupt ==
  /\ isInterruptUp /\ ~isAckUp
  /\ isInterruptUp' = FALSE
  /\ \/ server # "done" /\ server' = "stopping" /\ UNCHANGED exits
     \/ server' = "done" /\ exits' = exits + 1
  /\ UNCHANGED <<sent, isChunkDown, isAckUp, client, isHeld, buffered, taken>>

ReceiveChunk ==
  /\ isChunkDown
  /\ isChunkDown' = FALSE
  /\ IF client = "open"
       THEN IF buffered < Capacity
         THEN buffered' = buffered + 1 /\ isAckUp' = TRUE /\ UNCHANGED isHeld
         ELSE isHeld' = TRUE /\ UNCHANGED <<buffered, isAckUp>>
       ELSE UNCHANGED <<buffered, isAckUp, isHeld>>
  /\ UNCHANGED <<server, sent, exits, isInterruptUp, client, taken>>

ReceiveExit ==
  /\ exits > 0 /\ ~isChunkDown
  /\ exits' = exits - 1
  /\ client' = IF client = "open" THEN "ended" ELSE client
  /\ UNCHANGED <<server, sent, isChunkDown, isAckUp, isInterruptUp, isHeld, buffered, taken>>

(* The reader takes a chunk, which makes room for the one that waits. *)
Take ==
  /\ client # "cancelled"
  /\ buffered > 0
  /\ taken' = taken + 1
  /\ IF isHeld
       THEN isHeld' = FALSE /\ isAckUp' = TRUE /\ UNCHANGED buffered
       ELSE buffered' = buffered - 1 /\ UNCHANGED <<isHeld, isAckUp>>
  /\ UNCHANGED <<server, sent, isChunkDown, exits, isInterruptUp, client>>

Cancel ==
  /\ client = "open"
  /\ client' = "cancelled"
  /\ isInterruptUp' = TRUE
  /\ isHeld' = FALSE
  /\ buffered' = 0
  /\ UNCHANGED <<server, sent, isChunkDown, exits, isAckUp, taken>>

Next ==
  \/ Send \/ Finish \/ ReceiveAck \/ ReceiveInterrupt
  \/ ReceiveChunk \/ ReceiveExit \/ Take \/ Cancel

Fairness ==
  /\ WF_vars(Send) /\ WF_vars(Finish) /\ WF_vars(ReceiveAck) /\ WF_vars(ReceiveInterrupt)
  /\ WF_vars(ReceiveChunk) /\ WF_vars(ReceiveExit) /\ WF_vars(Take)

Spec == Init /\ [][Next]_vars
FairSpec == Spec /\ Fairness
-----------------------------------------------------------------------------
Bit(b) == IF b THEN 1 ELSE 0

TypeOK ==
  /\ server \in {"ready", "waiting", "stopping", "done"}
  /\ sent \in 0..Count
  /\ isChunkDown \in BOOLEAN
  /\ exits \in Nat
  /\ isAckUp \in BOOLEAN
  /\ isInterruptUp \in BOOLEAN
  /\ client \in {"open", "ended", "cancelled"}
  /\ isHeld \in BOOLEAN
  /\ buffered \in 0..Capacity
  /\ taken \in Nat

(* No chunk is lost or comes twice. *)
Accounted == client # "cancelled" => taken + buffered + Bit(isHeld) + Bit(isChunkDown) = sent

(* A chunk that isn't acknowledged keeps the server from sending another. *)
OneAtATime ==
  /\ Bit(isChunkDown) + Bit(isHeld) + Bit(isAckUp) <= 1
  /\ isChunkDown \/ isHeld \/ isAckUp => server # "ready"
  /\ client = "open" /\ server = "waiting" => isChunkDown \/ isHeld \/ isAckUp

Ended ==
  /\ isHeld => client = "open" /\ buffered = Capacity
  /\ isInterruptUp => client = "cancelled"
  /\ server = "stopping" => client = "cancelled"
  /\ client # "cancelled" /\ server = "done" =>
       /\ sent = Count
       /\ ~isChunkDown /\ ~isHeld /\ ~isAckUp
       /\ client = "open" => exits = 1
  /\ client = "ended" => server = "done"
  /\ exits > 0 => server = "done"
  /\ client = "cancelled" => isInterruptUp \/ server \in {"stopping", "done"}

Inv == TypeOK /\ Accounted /\ OneAtATime /\ Ended

(* A reader that sees the end got every chunk. *)
Complete == client = "ended" /\ buffered = 0 => taken = Count

(* The client never holds more than its buffer and one chunk. *)
Bounded == buffered + Bit(isHeld) + Bit(isChunkDown) <= Capacity + 1

(* The server stops when the reader is gone. *)
Stops == client = "cancelled" ~> server = "done"
Ends == <>(client = "cancelled" \/ (client = "ended" /\ taken = Count))
=============================================================================
