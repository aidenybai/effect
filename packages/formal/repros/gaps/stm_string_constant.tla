------------------------ MODULE stm_string_constant ------------------------
\* The spec of stm-refines-string-constant.tla.ts. TLC and `tla stm_string_constant.tla` both pass it.
CONSTANT Names
VARIABLE store
Init == store = [n \in Names |-> 0]
Next == \E v \in {0, 1} : store' = [store EXCEPT !["x"] = v]
Spec == Init /\ [][Next]_store
=============================================================================
