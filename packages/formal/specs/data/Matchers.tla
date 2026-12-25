------------------------------ MODULE Matchers ------------------------------
(***************************************************************************)
(* The two kinds of matcher of `Match.ts`.                                 *)
(*                                                                         *)
(* `Match.type` collects the cases and goes through them when it gets an   *)
(* input.  `Match.value` has its input from the start: it asks each case   *)
(* when it is added, and keeps the first answer.  The handler of a case is *)
(* called by the first one that matches, so both must give the same.       *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS Inputs,
          MaxCases  \* Limits the model, not the proofs

VARIABLES cases,    \* The cases in their order
          decided,  \* For each input, the case that its value matcher took, or 0
          asked,    \* The last input of the type matcher
          answer    \* The case that the type matcher took for it, or 0

vars == <<cases, decided, asked, answer>>

(* A case holds for the inputs that its guard accepts (`when`) or doesn't accept (`not`) *)
Cases == [isWhen : BOOLEAN, guard : SUBSET Inputs]

Matches(case, input) == (input \in case.guard) = case.isWhen

(* The loop of `result` stops at the first case that matches *)
First(cs, input) ==
  LET found == {i \in 1..Len(cs) : Matches(cs[i], input)} IN
  IF found = {} THEN 0 ELSE CHOOSE i \in found : \A j \in found : i <= j

Init ==
  /\ cases = << >>
  /\ decided = [x \in Inputs |-> 0]
  /\ asked \in Inputs
  /\ answer = 0

(* Match.when, Match.not and all that is made from them *)
Add(case) ==
  /\ Len(cases) < MaxCases
  /\ cases' = Append(cases, case)
  /\ decided' = [x \in Inputs |->
       IF decided[x] # 0 THEN decided[x]
       ELSE IF Matches(case, x) THEN Len(cases) + 1
       ELSE 0]
  /\ answer' = First(cases', asked)
  /\ UNCHANGED asked

Ask(input) ==
  /\ asked' = input
  /\ answer' = First(cases, input)
  /\ UNCHANGED <<cases, decided>>

Next == (\E case \in Cases : Add(case)) \/ (\E x \in Inputs : Ask(x))

Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------

TypeOK ==
  /\ cases \in Seq(Cases)
  /\ decided \in [Inputs -> 0..Len(cases)]
  /\ asked \in Inputs
  /\ answer \in 0..Len(cases)

(* `Match.value(x)` and `Match.type()` applied to x take the same case *)
SameCase == answer = decided[asked]

(* It is a case that matches, and no earlier one does *)
FirstCaseWins ==
  \A x \in Inputs : decided[x] # 0 =>
    /\ Matches(cases[decided[x]], x)
    /\ \A i \in 1..(decided[x] - 1) : ~Matches(cases[i], x)

(* `exhaustive` and `orElseAbsurd` throw, and `option` gives none, only for an input without a case *)
NoneMeansNone == \A x \in Inputs : decided[x] = 0 => \A i \in 1..Len(cases) : ~Matches(cases[i], x)

(* A later case never changes what is decided *)
IsStable == [][\A x \in Inputs : decided[x] # 0 => decided'[x] = decided[x]]_vars
=============================================================================
