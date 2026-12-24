-------------------------- MODULE RpcStreamPrograms ---------------------------
(* The stream that RpcStream.tla.ts runs: three chunks and a buffer for one. *)
EXTENDS Integers

VARIABLES server, sent, isChunkDown, exits, isAckUp, isInterruptUp, client, isHeld, buffered, taken

Stream == INSTANCE RpcStream WITH Count <- 3, Capacity <- 1
Spec == Stream!Spec
FairSpec == Stream!FairSpec
Inv == Stream!Inv
Stops == Stream!Stops
Ends == Stream!Ends
=============================================================================
