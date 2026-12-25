------------------------------- MODULE SseSample -------------------------------
(* The finite instance of Sse that Sse.tla.ts runs the real parser on. *)
VARIABLES feeds, text, events

SampleChunks == {
  <<"d", "a", "t", "a", ":", " ", "x", "LF">>,
  <<"e", "v", "e", "n", "t", ":", "y", "CR">>,
  <<"i", "d", ":">>,
  <<"r", "e", "t", "r", "y", ":", "1", "CR", "LF">>,
  <<"1">>,
  <<"CR">>,
  <<"LF">>,
  <<"BOM">>
}

Sse == INSTANCE Sse WITH Chunks <- SampleChunks, MaxFeeds <- 5

Spec == Sse!Spec

DependsOnTextAlone == Sse!DependsOnTextAlone

NeverTakesBack == Sse!NeverTakesBack
=============================================================================
