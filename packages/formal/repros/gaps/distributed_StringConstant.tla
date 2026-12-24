---- MODULE distributed_StringConstant ----
CONSTANT Elements
VARIABLE status
Init == status = [e \in Elements |-> "absent"]
Next == \E e \in Elements : status[e] = "absent" /\ status' = [status EXCEPT ![e] = "pending"]
Spec == Init /\ [][Next]_status
====
