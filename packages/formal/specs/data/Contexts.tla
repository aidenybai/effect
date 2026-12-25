----------------------------- MODULE Contexts -----------------------------
(***************************************************************************)
(* How a Context keeps its services: a map that is shared with other       *)
(* contexts, and the services added since. Reads that reach the map often  *)
(* enough, and additions beyond the limit, copy both into a new map.       *)
(* `model` is what the docs describe: a map from keys to services.         *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS
  Keys,
  (* The keys whose services a fiber caches *)
  Cached,
  Services,
  (* The limits `maxDepth` and `FlattenAfterBaseHits` *)
  MaxDepth, EnoughHits

None == "none"
ASSUME Constants ==
  /\ IsFiniteSet(Keys) /\ Cached \subseteq Keys
  /\ None \notin Services
  /\ MaxDepth \in Nat /\ EnoughHits \in Nat

(* `memo` is what a fiber cached when it first saw the cache token of the context *)
VARIABLES base, added, hits, model, memo
vars == <<base, added, hits, model, memo>>

Maps == [Keys -> Services \cup {None}]
Empty == [k \in Keys |-> None]
Has(map) == {k \in Keys : map[k] # None}
(* The services of `over` win *)
Over(over, under) == [k \in Keys |-> IF over[k] # None THEN over[k] ELSE under[k]]
Look(k) == IF added[k] # None THEN added[k] ELSE base[k]
CachedOf(map) == [k \in Cached |-> map[k]]

Init ==
  /\ base \in Maps
  /\ added = Empty /\ hits = 0
  /\ model = base
  /\ memo = CachedOf(base)

Flat(map) == base' = map /\ added' = Empty /\ hits' = 0
Layered(map) == base' = base /\ added' = map /\ hits' = 0

Add(k, s) ==
  /\ model' = [model EXCEPT ![k] = s]
  /\ memo' = IF k \in Cached THEN CachedOf(model') ELSE memo
  /\ IF added[k] = None /\ Cardinality(Has(added)) >= MaxDepth
     THEN Flat([Over(added, base) EXCEPT ![k] = s])
     ELSE Layered([added EXCEPT ![k] = s])

(* A read of a service in the map below *)
Read(k) ==
  /\ Has(added) # {} /\ added[k] = None /\ base[k] # None
  /\ UNCHANGED <<model, memo>>
  /\ IF hits + 1 >= Cardinality(Has(base)) /\ hits + 1 >= EnoughHits
     THEN Flat(Over(added, base))
     ELSE hits' = hits + 1 /\ UNCHANGED <<base, added>>

Omit(k) ==
  /\ model' = [model EXCEPT ![k] = None]
  /\ memo' = CachedOf(model')
  /\ Flat([Over(added, base) EXCEPT ![k] = None])

Merge(that) ==
  LET both == Over(that, added) IN
  /\ Has(that) # {}
  /\ model' = Over(that, model)
  /\ memo' = IF Has(that) \cap Cached # {} THEN CachedOf(model') ELSE memo
  /\ IF Cardinality(Has(both)) <= MaxDepth /\ Has(both) \cap Has(base) = {} /\ Has(model) # {}
     THEN Layered(both)
     ELSE Flat(Over(that, Over(added, base)))

Next ==
  \/ \E k \in Keys, s \in Services : Add(k, s)
  \/ \E k \in Keys : Read(k) \/ Omit(k)
  \/ \E that \in Maps : Merge(that)
Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* A lookup gives the service that was added last *)
SameAsTheMap == \A k \in Keys : Look(k) = model[k]
(* A lookup passes at most MaxDepth services before it reaches the map *)
Bounded == Cardinality(Has(added)) <= MaxDepth
(* A fiber may keep what it cached for as long as the token of its context is the same *)
CacheIsCurrent == \A k \in Cached : memo[k] = model[k]
=============================================================================
