---- MODULE distributed_CapturedConstant ----
CONSTANT None
VARIABLE holder
Init == holder = None
Next == holder = None /\ holder' = 1
Spec == Init /\ [][Next]_holder
====
