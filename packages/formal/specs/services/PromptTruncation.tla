-------------------------- MODULE PromptTruncation ----------------------------
(* Cuts a prompt to a number of tokens: keeps messages from the end while     *)
(* they fit. Cost[k] is the number of tokens of the last k messages.          *)
EXTENDS Integers

CONSTANTS Count, Limit, Cost

ASSUME Types ==
  /\ Count \in Nat /\ Limit \in Int
  /\ Cost \in [0..Count -> Nat]
  /\ \A i, j \in 0..Count : i <= j => Cost[i] <= Cost[j]

VARIABLES kept, isDone

vars == <<kept, isDone>>

Init == kept = 0 /\ isDone = FALSE

Take ==
  /\ ~isDone /\ kept < Count /\ Cost[kept + 1] <= Limit
  /\ kept' = kept + 1
  /\ UNCHANGED isDone

Stop ==
  /\ ~isDone
  /\ kept = Count \/ Cost[kept + 1] > Limit
  /\ isDone' = TRUE
  /\ UNCHANGED kept

Next == Take \/ Stop

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
-----------------------------------------------------------------------------
Inv ==
  /\ kept \in 0..Count /\ isDone \in BOOLEAN
  /\ kept > 0 => Cost[kept] <= Limit
  /\ isDone => kept = Count \/ Cost[kept + 1] > Limit

(* It keeps as many as fit, and an empty prompt when none does. *)
Longest == isDone => \A k \in 1..Count : Cost[k] <= Limit <=> k <= kept

Finishes == <>isDone
=============================================================================
