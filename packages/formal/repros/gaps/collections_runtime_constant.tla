---------------------- MODULE collections_runtime_constant ----------------------
CONSTANT Absent
VARIABLES m
Init == m = Absent
Next == UNCHANGED m
Spec == Init /\ [][Next]_m
=============================================================================
