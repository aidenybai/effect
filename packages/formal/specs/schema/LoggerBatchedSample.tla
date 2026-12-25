------------------------- MODULE LoggerBatchedSample -------------------------
(* LoggerBatched with few entries, for the model checker. *)
EXTENDS LoggerBatched

FewLogged == (logged < 5 /\ Log) \/ Window \/ Flushed \/ Close \/ Drain \/ Closed
SampleSpec == Init /\ [][FewLogged]_vars /\ WF_vars(Flushed) /\ WF_vars(Drain) /\ WF_vars(Closed)
=============================================================================
