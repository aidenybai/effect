------------------- MODULE collections_refines_substitution -------------------
EXTENDS Naturals

CONSTANT Limit

Two == 2

VARIABLE count

Init == count = 0

Next == count' = (count + 1) % Limit

Spec == Init /\ [][Next]_count
=============================================================================
