-------------------------- MODULE OtlpDeltasSample --------------------------
(* OtlpDeltas with small values, for the model checker. *)
EXTENDS OtlpDeltas

SampleNext ==
  \/ \E value \in total .. 4 : total' = value /\ Observe
  \/ Remove \/ Send \/ Accept \/ Reject
SampleSpec == Init /\ [][SampleNext]_vars

FewReports == reported <= 8
=============================================================================
