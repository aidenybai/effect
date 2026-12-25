------------------------------ MODULE Counter ------------------------------
EXTENDS Naturals
CONSTANT Slots
VARIABLE used
Init == used = 0
Next == used < Slots /\ used' = used + 1
Spec == Init /\ [][Next]_used
=============================================================================
