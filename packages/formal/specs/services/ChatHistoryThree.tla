--------------------------- MODULE ChatHistoryThree ---------------------------
EXTENDS Integers

VARIABLES phase, size, place, saw

History == INSTANCE ChatHistory WITH Calls <- 1..3, Streams <- {2}

Spec == History!Spec

Inv == History!Inv
=============================================================================
