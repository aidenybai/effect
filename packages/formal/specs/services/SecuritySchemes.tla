--------------------------- MODULE SecuritySchemes ---------------------------
(* The security schemes of an HttpApi middleware, which are tried in order    *)
(* until one accepts the request. The handler runs inside that scheme, and    *)
(* its failure is the answer: it isn't a reason to try the next scheme.       *)
EXTENDS Integers

CONSTANTS
  Count,      \* how many schemes there are
  Accepting   \* the ones that accept the credentials of the request

ASSUME Schemes == Count \in Nat \ {0} /\ Accepting \subseteq 1..Count

VARIABLES
  next,       \* the scheme to try
  runs,       \* how often the handler ran
  answer      \* "none", the outcome of the handler, or "denied"

vars == <<next, runs, answer>>

Init ==
  /\ next = 1
  /\ runs = 0
  /\ answer = "none"

Accept ==
  /\ answer = "none" /\ next \in Accepting
  /\ runs' = runs + 1
  /\ answer' \in {"success", "failure"}
  /\ UNCHANGED next

Deny ==
  /\ answer = "none" /\ next <= Count /\ next \notin Accepting
  /\ next' = next + 1
  /\ answer' = IF next = Count THEN "denied" ELSE "none"
  /\ UNCHANGED runs

Next == Accept \/ Deny

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
-----------------------------------------------------------------------------
Inv ==
  /\ next \in 1..(Count + 1)
  /\ runs \in Nat
  /\ answer \in {"none", "success", "failure", "denied"}
  \* Every scheme before the current one has denied the request.
  /\ \A scheme \in Accepting: next <= scheme
  /\ answer = "none" => next <= Count
  /\ answer = "denied" <=> next = Count + 1
  \* The handler runs once if a scheme accepts, and else never.
  /\ runs = IF answer \in {"success", "failure"} THEN 1 ELSE 0
  /\ runs = 1 => next \in Accepting

(* A request gets past the middleware only if a scheme accepts it. *)
Guarded == runs > 0 => Accepting # {}

(* And it does if one accepts it. *)
Served == answer = "denied" => Accepting = {}

Answers == <>(answer # "none")
=============================================================================
