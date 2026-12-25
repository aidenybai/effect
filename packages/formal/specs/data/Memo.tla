------------------------------- MODULE Memo -------------------------------
(***************************************************************************)
(* memoize and memoizeIdempotent of Function.ts, for any function between  *)
(* any objects.                                                            *)
(***************************************************************************)
EXTENDS Naturals

CONSTANT Objects

(* The function, whether memoizeIdempotent wraps it, what is cached, how often the function ran for *)
(* each object, and the last call and its result                                                    *)
VARIABLES f, idempotent, cache, runs, argument, result
vars == <<f, idempotent, cache, runs, argument, result>>

None == "none"
ASSUME NoneIsNoObject == None \notin Objects

Idempotent(g) == \A x \in Objects : g[g[x]] = g[x]

Init ==
  /\ f \in [Objects -> Objects]
  /\ idempotent \in BOOLEAN
  /\ idempotent => Idempotent(f)
  /\ cache = [x \in Objects |-> None]
  /\ runs = [x \in Objects |-> 0]
  /\ argument = None /\ result = None

Hit(x) ==
  /\ cache[x] # None
  /\ result' = cache[x]
  /\ UNCHANGED <<cache, runs>>

Miss(x) ==
  /\ cache[x] = None
  /\ result' = f[x]
  /\ runs' = [runs EXCEPT ![x] = @ + 1]
  /\ cache' = [y \in Objects |->
       IF y = x \/ (idempotent /\ y = f[x]) THEN f[x] ELSE cache[y]]

Call(x) ==
  /\ argument' = x
  /\ Hit(x) \/ Miss(x)
  /\ UNCHANGED <<f, idempotent>>

Next == \E x \in Objects : Call(x)
Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* The wrapped function gives what the function gives *)
GivesTheResult == argument # None => result = f[argument]
(* which runs once for an object at most *)
RunsOnce == \A x \in Objects : runs[x] <= 1
(* and never for a result of memoizeIdempotent that was returned before *)
KnowsItsResults == idempotent /\ argument # None => cache[result] = result
=============================================================================
