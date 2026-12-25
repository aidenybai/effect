-------------------------- MODULE DerivedConstant --------------------------
EXTENDS Integers
CONSTANT Steps
VARIABLE count
NegativeSteps == {-1}
Init == count = 0
Next == \E n \in Steps : count' = count + n /\ count' >= -3
Spec == Init /\ [][Next]_count
=============================================================================
