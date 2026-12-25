------------------------- MODULE AtomRegistryDiamond -------------------------
(* AtomRegistry for the atoms of AtomRegistry.tla.ts. The atom top reads a *)
(* twice, once through sum.                                                *)
EXTENDS Naturals

VARIABLE value

Nodes == {"a", "b", "sum", "top"}
Sources == {"a", "b"}
Values == 0..2
Parents == [n \in Nodes |-> IF n = "sum" THEN {"a", "b"}
                           ELSE IF n = "top" THEN {"a", "sum"} ELSE {}]
Compute(n, inputs) ==
  IF n = "sum" THEN (inputs["a"] + inputs["b"]) % 3
  ELSE IF n = "top" THEN (inputs["a"] + 2 * inputs["sum"]) % 3 ELSE 0

Registry == INSTANCE AtomRegistry
Spec == Registry!Spec
Inv == Registry!Inv
=============================================================================
