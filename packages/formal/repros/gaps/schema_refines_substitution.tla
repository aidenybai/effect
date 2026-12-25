---------------------- MODULE schema_refines_substitution ----------------------
EXTENDS Integers
CONSTANT Steps
VARIABLE count
Sample == {1, 2}
Init == count = 0
Next == \E step \in Steps : count < 4 /\ count' = count + step
Spec == Init /\ [][Next]_count
===============================================================================
