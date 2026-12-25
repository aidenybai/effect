------------------------------- MODULE Steps -------------------------------
EXTENDS Integers
CONSTANT Limit
Two == 2
VARIABLE count
Init == count = 0
Next == count < Limit /\ count' = count + 1
Spec == Init /\ [][Next]_count
=============================================================================
