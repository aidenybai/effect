\* `tla CfgSubstitution.tla` finds no error. The gap is in cfg-substitution.tla.ts.
---- MODULE CfgSubstitution ----
EXTENDS Naturals
CONSTANT Limit
VARIABLE n
Init == n = 0
Next == n < Limit /\ n' = n + 1
Spec == Init /\ [][Next]_n
Two == 2
====
