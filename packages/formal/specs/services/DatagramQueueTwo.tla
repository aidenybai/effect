-------------------------- MODULE DatagramQueueTwo ---------------------------
EXTENDS Integers

VARIABLES isSliding, arrived, first, size, taken, dropped, lost, last, waiting, hasFailed

Queue == INSTANCE DatagramQueue WITH Capacity <- 2

Spec == Queue!Spec

Inv == Queue!Inv

Bound == Queue!Bound
=============================================================================
