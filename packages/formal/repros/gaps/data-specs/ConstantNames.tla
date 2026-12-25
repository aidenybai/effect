--------------------------- MODULE ConstantNames ---------------------------
EXTENDS Naturals
CONSTANTS Last, Steps
VARIABLE count
Init == count = 0
Next == \E n \in Steps : count' = count + n /\ count' <= Last
Spec == Init /\ [][Next]_count
=============================================================================
