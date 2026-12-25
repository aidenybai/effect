--------------------------- MODULE HistogramSample ---------------------------
(* Histogram with few boundaries and values, for the model checker. *)
EXTENDS Histogram

Values == 0 .. 4

SampleNext == (\E v \in Values : Len(seen) < 2 /\ Observe(v)) \/ Narrow \/ Record
SampleSpec ==
  /\ bounds \in [Indexes -> 1 .. 4]
  /\ Sorted
  /\ seen = <<>>
  /\ counts = [i \in 0 .. Size |-> 0]
  /\ value = 0 /\ from = 0 /\ to = 0 /\ searching = FALSE
  /\ [][SampleNext]_vars
  /\ WF_vars(Narrow \/ Record)
=============================================================================
