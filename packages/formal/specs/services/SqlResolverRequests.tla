------------------------ MODULE SqlResolverRequests --------------------------
(* SqlResolver for the requests of SqlResolver.tla.ts. The first two look    *)
(* for the same row outside of a transaction. The third one is made in a     *)
(* transaction and there is no row for it.                                   *)
EXTENDS Naturals

VARIABLES phase, batches, answer

Request == 1..3
Transaction == {0, 1}
Rows == {1}
IdOf == [r \in Request |-> IF r = 3 THEN 2 ELSE 1]
Home == [r \in Request |-> IF r = 3 THEN 1 ELSE 0]

Resolver == INSTANCE SqlResolver
Spec == Resolver!Spec
FairSpec == Resolver!FairSpec
Inv == Resolver!Inv
Ends == Resolver!Ends
=============================================================================
