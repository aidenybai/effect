------------------------------- MODULE Chars -------------------------------
EXTENDS Integers
CONSTANT Keys
VARIABLE last
Init == last = [k \in Keys |-> 0]
Next == \E k \in Keys : last' = [last EXCEPT ![k] = 1]
Spec == Init /\ [][Next]_last
=============================================================================
