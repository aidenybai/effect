----------------------- MODULE Refined ------------------------
CONSTANT None
VARIABLE value
Init == value = None
Next == UNCHANGED value
Spec == Init /\ [][Next]_value
=============================================================================
