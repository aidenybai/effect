\* `tla tlapm repros/gaps/schema_mixed_operators.tla` prints "All 1 obligation proved".
\* It should reject the module, as SANY (`tla`, too) and tlapm 1.6 do: % and + have
\* overlapping precedences, so `x % 128 + 128` needs parentheses.
---- MODULE schema_mixed_operators ----
EXTENDS Integers
Byte(x) == x % 128 + 128
THEOREM Byte(1) = Byte(1) BY DEF Byte
====
