------------------------- MODULE WebSocketSessionTwo --------------------------
VARIABLES
  isReleased, isConnected, hasEnded, isPaused, arrived, taken, isPulling,
  queued, written

Session == INSTANCE WebSocketSession WITH HighWaterMark <- 2

Spec == Session!Spec

Inv == Session!Inv

Bound == Session!Bound
=============================================================================
