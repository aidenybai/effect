------------------------------- MODULE Spec -------------------------------
CONSTANT Names
VARIABLE name
Init == name = "a"
Next == name' \in Names
Spec == Init /\ [][Next]_name
=============================================================================
