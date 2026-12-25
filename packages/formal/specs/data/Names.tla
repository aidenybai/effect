------------------------------- MODULE Names -------------------------------
(***************************************************************************)
(* How the Module of Codegen.ts gives out names. A scope is inside its     *)
(* enclosing scopes. A name that is in use can't be declared again where   *)
(* one of the two would hide the other.                                    *)
(***************************************************************************)
EXTENDS Naturals

(* A scope is the set of its own label and the labels of the scopes around it *)
CONSTANTS Scopes, Names, Reserved

Inside(s, t) == t \subseteq s /\ t # s

(* The names that a scope declares, and those that a scope inside it does *)
VARIABLES taken, nested
vars == <<taken, nested>>

Init == taken = [s \in Scopes |-> {}] /\ nested = [s \in Scopes |-> {}]

IsFree(s, n) ==
  /\ n \notin Reserved /\ n \notin nested[s] /\ n \notin taken[s]
  /\ \A t \in Scopes : Inside(s, t) => n \notin taken[t]

Declare(s, n) ==
  /\ IsFree(s, n)
  /\ taken' = [taken EXCEPT ![s] = @ \cup {n}]
  /\ nested' = [t \in Scopes |-> IF Inside(s, t) THEN nested[t] \cup {n} ELSE nested[t]]

Next == \E s \in Scopes, n \in Names : Declare(s, n)
Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
NothingIsHidden == \A s, t \in Scopes : Inside(s, t) => taken[s] \cap taken[t] = {}
NothingIsReserved == \A s \in Scopes : taken[s] \cap Reserved = {}
(* A scope refuses no name without a reason *)
NestedIsUsed == \A t \in Scopes : \A n \in nested[t] : \E s \in Scopes : Inside(s, t) /\ n \in taken[s]
=============================================================================
