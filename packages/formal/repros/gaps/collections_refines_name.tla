------------------------ MODULE collections_refines_name ------------------------
VARIABLES m
Init == m = 0
Next == UNCHANGED m
Spec == Init /\ [][Next]_m
=============================================================================
