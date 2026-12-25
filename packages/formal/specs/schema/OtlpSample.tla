----------------------------- MODULE OtlpSample -----------------------------
(* OtlpOffsets with a bound on the items, for TLC. *)
EXTENDS OtlpOffsets

CONSTANT MaxItems

SampleSpec == Init /\ [][Next /\ accepted' <= MaxItems]_vars /\ WF_vars(Progress)
=============================================================================
