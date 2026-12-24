-------------------- MODULE streams_refines_substitution --------------------
EXTENDS Integers
CONSTANT Limit
VARIABLE count
LimitValue == [k \in {"a", "b"} |-> 1]
Init == count = 0
Next == count < Limit["a"] /\ count' = count + 1
Spec == Init /\ [][Next]_count
============================================================================
