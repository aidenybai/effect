\* `tla StringConstant.tla` finds no error. The gap is in string-constant.tla.ts.
---- MODULE StringConstant ----
CONSTANT Rows
VARIABLE rows
Init == rows = {}
Next == \E row \in Rows: rows' = rows \cup {row}
Spec == Init /\ [][Next]_rows
====
