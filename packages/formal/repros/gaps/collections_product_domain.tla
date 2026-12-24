---------------------- MODULE collections_product_domain ----------------------
VARIABLES left, right
Keys == {1, 2} \X {1}
Found(key) == right[1]
Init == left = [key \in Keys |-> 0] /\ right = <<{}>>
Next == \E key \in Keys :
  /\ left' = [other \in Keys |-> IF other \in Found(key) THEN 0 ELSE left[other]]
  /\ UNCHANGED right
Spec == Init /\ [][Next]_<<left, right>>
=============================================================================
