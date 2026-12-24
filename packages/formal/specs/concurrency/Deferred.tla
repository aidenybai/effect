------------------------------ MODULE Deferred ------------------------------
(***************************************************************************)
(* effect/Deferred: a variable that is set once, by the first completion.  *)
(*                                                                         *)
(*   result   None, or what the deferred was completed with                *)
(*   waiting  fibers that wait for the result                              *)
(*   got[f]   what a fiber that is done waiting saw                        *)
(*   wins     completions that returned true                               *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Fibers, Results

None == 0

ASSUME ConstantTypes == None \notin Results

VARIABLES result, waiting, got, wins

vars == <<result, waiting, got, wins>>

Init == result = None /\ waiting = {} /\ got = [f \in {} |-> None] /\ wins = 0

Give(F, r) == got' = [f \in DOMAIN got \cup F |-> IF f \in F THEN r ELSE got[f]]

Await(f) ==
  /\ f \notin waiting \cup DOMAIN got
  /\ IF result = None
     THEN waiting' = waiting \cup {f} /\ got' = got
     ELSE Give({f}, result) /\ waiting' = waiting
  /\ UNCHANGED <<result, wins>>

Complete(r) ==
  /\ result = None
  /\ result' = r
  /\ wins' = wins + 1
  /\ Give(waiting, r)
  /\ waiting' = {}

Interrupt(f) ==
  /\ f \in waiting
  /\ waiting' = waiting \ {f}
  /\ UNCHANGED <<result, got, wins>>

Next ==
  \/ \E f \in Fibers : Await(f) \/ Interrupt(f)
  \/ \E r \in Results : Complete(r)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ result \in Results \cup {None}
  /\ wins \in Nat
  /\ got \in [DOMAIN got -> Results]
  /\ waiting \cap DOMAIN got = {}

(* Nobody waits for a result that is there. *)
NobodyLeftBehind == result # None => waiting = {}

EveryoneSeesTheResult == \A f \in DOMAIN got : got[f] = result

OneWinner == wins = IF result = None THEN 0 ELSE 1

Inv == TypeOK /\ NobodyLeftBehind /\ EveryoneSeesTheResult /\ OneWinner

ResultIsFinal == [][result # None => result' = result]_vars
=============================================================================
