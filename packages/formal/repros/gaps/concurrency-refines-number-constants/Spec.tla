------------------------------- MODULE Spec -------------------------------
CONSTANTS Values, None
VARIABLE value
Init == value = None
Next == value = None /\ value' \in Values
Spec == Init /\ [][Next]_value
=============================================================================
