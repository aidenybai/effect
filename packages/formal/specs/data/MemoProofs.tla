---------------------------- MODULE MemoProofs ----------------------------
EXTENDS Memo, TLAPS

Types ==
  /\ f \in [Objects -> Objects] /\ idempotent \in BOOLEAN
  /\ cache \in [Objects -> Objects \cup {None}] /\ runs \in [Objects -> Nat]
  /\ argument \in Objects \cup {None} /\ result \in Objects \cup {None}

(* What is in the cache came in with its result *)
Known == idempotent => \A x \in Objects : cache[x] # None => cache[f[x]] = f[x]

Inv ==
  /\ Types
  /\ idempotent => Idempotent(f)
  /\ \A x \in Objects : cache[x] # None => cache[x] = f[x]
  /\ \A x \in Objects : runs[x] <= (IF cache[x] = None THEN 0 ELSE 1)
  /\ Known
  /\ GivesTheResult
  /\ KnowsItsResults

LEMMA Initial == Init => Inv
  BY DEF Init, Inv, Known, Types, GivesTheResult, KnowsItsResults

LEMMA Step == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF Inv, Known, Types, GivesTheResult, KnowsItsResults, Idempotent, vars
<1>2. ASSUME NEW x \in Objects, Call(x), Hit(x) PROVE Inv'
  <2>1. /\ f' = f /\ idempotent' = idempotent /\ cache' = cache /\ runs' = runs
        /\ argument' = x /\ result' = cache[x] /\ cache[x] # None
    BY <1>2 DEF Call, Hit
  <2>2. cache[x] = f[x] /\ f[x] \in Objects /\ (idempotent => f[f[x]] = f[x])
    BY <2>1 DEF Inv, Types, Idempotent
  <2>3. Types' /\ GivesTheResult'
    BY <2>1, <2>2 DEF Inv, Types, GivesTheResult
  <2>4. KnowsItsResults'
    BY <2>1, <2>2 DEF Inv, Known, KnowsItsResults
  <2>5. Known' /\ (idempotent => Idempotent(f))' /\ (\A y \in Objects : cache[y] # None => cache[y] = f[y])'
        /\ (\A y \in Objects : runs[y] <= (IF cache[y] = None THEN 0 ELSE 1))'
    BY <2>1 DEF Inv, Known, Idempotent
  <2> QED BY <2>3, <2>4, <2>5 DEF Inv
<1>3. ASSUME NEW x \in Objects, Call(x), Miss(x) PROVE Inv'
  <2>1. /\ f' = f /\ idempotent' = idempotent /\ argument' = x /\ result' = f[x] /\ f[x] \in Objects
        /\ f[x] # None /\ cache[x] = None /\ runs[x] = 0
    BY <1>3, NoneIsNoObject DEF Inv, Types, Call, Miss
  <2>2. /\ cache' \in [Objects -> Objects \cup {None}]
        /\ \A y \in Objects : cache'[y] = IF y = x \/ (idempotent /\ y = f[x]) THEN f[x] ELSE cache[y]
    BY <1>3, <2>1 DEF Inv, Types, Miss
  <2>3. /\ runs' \in [Objects -> Nat] /\ runs'[x] = 1
        /\ \A y \in Objects : y # x => runs'[y] = runs[y]
    BY <1>3, <2>1 DEF Inv, Types, Miss
  <2>4. Types'
    BY <2>1, <2>2, <2>3 DEF Inv, Types
  <2>5. idempotent => f[f[x]] = f[x]
    BY DEF Inv, Idempotent
  <2>6. \A y \in Objects : cache'[y] # None => cache'[y] = f'[y]
    BY <2>1, <2>2, <2>5 DEF Inv
  <2>7. \A y \in Objects : runs'[y] <= (IF cache'[y] = None THEN 0 ELSE 1)
    <3> SUFFICES ASSUME NEW y \in Objects PROVE runs'[y] <= (IF cache'[y] = None THEN 0 ELSE 1)
      OBVIOUS
    <3>1. CASE y = x
      BY <3>1, <2>1, <2>2, <2>3
    <3>2. CASE y # x
      <4>1. runs'[y] = runs[y] /\ runs[y] \in Nat /\ runs[y] <= (IF cache[y] = None THEN 0 ELSE 1)
        BY <3>2, <2>3 DEF Inv, Types
      <4>2. cache[y] # None => cache'[y] # None
        BY <3>2, <2>1, <2>2
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2
  <2>8. GivesTheResult' /\ KnowsItsResults'
    BY <2>1, <2>2 DEF GivesTheResult, KnowsItsResults
  <2>9. (idempotent => Idempotent(f))'
    BY <2>1 DEF Inv, Idempotent
  <2>10. Known'
    BY <2>1, <2>2, <2>5 DEF Inv, Known, Types
  <2> QED BY <2>4, <2>6, <2>7, <2>8, <2>9, <2>10 DEF Inv
<1> QED BY <1>1, <1>2, <1>3 DEF Next, Call

THEOREM Safe == Spec => [](GivesTheResult /\ RunsOnce /\ KnowsItsResults)
<1>1. Inv => GivesTheResult /\ RunsOnce /\ KnowsItsResults
  <2>1. ASSUME Inv, NEW x \in Objects PROVE runs[x] <= 1
    BY <2>1 DEF Inv, Types
  <2> QED BY <2>1 DEF Inv, RunsOnce
<1> QED BY <1>1, Initial, Step, PTL DEF Spec
=============================================================================
