------------------------ MODULE PromptTruncationThree -------------------------
EXTENDS Integers

VARIABLES kept, isDone

Costs == [k \in 0..3 |-> <<0, 2, 2, 5>>[k + 1]]

Truncation == INSTANCE PromptTruncation WITH Count <- 3, Limit <- 4, Cost <- Costs

Spec == Truncation!Spec

Inv == Truncation!Inv /\ Truncation!Longest

Finishes == Truncation!Finishes
=============================================================================
