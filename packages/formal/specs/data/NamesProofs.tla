---------------------------- MODULE NamesProofs ----------------------------
EXTENDS Names, TLAPS

Types == taken \in [Scopes -> SUBSET Names] /\ nested \in [Scopes -> SUBSET Names]
(* `nested` knows every name of the scopes inside *)
Known == \A s, t \in Scopes : Inside(s, t) => taken[s] \subseteq nested[t]
Inv == Types /\ Known /\ NothingIsHidden /\ NothingIsReserved /\ NestedIsUsed

LEMMA Initial == Init => Inv
  BY DEF Init, Inv, Types, Known, NothingIsHidden, NothingIsReserved, NestedIsUsed

LEMMA Declaring == ASSUME Inv, NEW s \in Scopes, NEW n \in Names, Declare(s, n) PROVE Inv'
<1>1. /\ taken' \in [Scopes -> SUBSET Names]
      /\ \A t \in Scopes : taken'[t] = IF t = s THEN taken[t] \cup {n} ELSE taken[t]
  BY DEF Inv, Types, Declare
<1>2. /\ nested' \in [Scopes -> SUBSET Names]
      /\ \A t \in Scopes : nested'[t] = IF Inside(s, t) THEN nested[t] \cup {n} ELSE nested[t]
  BY DEF Inv, Types, Declare
<1>3. Known'
  BY <1>1, <1>2 DEF Inv, Known
<1>4. NothingIsHidden'
  <2> SUFFICES ASSUME NEW t \in Scopes, NEW u \in Scopes, Inside(t, u)
               PROVE taken'[t] \cap taken'[u] = {}
    BY DEF NothingIsHidden
  <2>1. t # u /\ taken[t] \cap taken[u] = {} /\ taken[t] \subseteq nested[u]
    BY DEF Inv, NothingIsHidden, Known, Inside
  <2>2. CASE t = s
    BY <2>1, <2>2, <1>1 DEF Declare, IsFree
  <2>3. CASE u = s
    BY <2>1, <2>3, <1>1 DEF Declare, IsFree
  <2>4. CASE t # s /\ u # s
    BY <2>1, <2>4, <1>1
  <2> QED BY <2>2, <2>3, <2>4
<1>5. NothingIsReserved'
  BY <1>1 DEF Inv, NothingIsReserved, Declare, IsFree
<1>6. NestedIsUsed'
  BY <1>1, <1>2 DEF Inv, NestedIsUsed
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF Inv, Types

THEOREM Safe == Spec => [](NothingIsHidden /\ NothingIsReserved /\ NestedIsUsed)
<1>1. Inv /\ [Next]_vars => Inv'
  BY Declaring DEF Next, vars, Inv, Types, Known, NothingIsHidden, NothingIsReserved, NestedIsUsed
<1>2. Inv => NothingIsHidden /\ NothingIsReserved /\ NestedIsUsed
  BY DEF Inv
<1> QED BY <1>1, <1>2, Initial, PTL DEF Spec
=============================================================================
