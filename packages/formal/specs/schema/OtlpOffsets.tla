----------------------------- MODULE OtlpOffsets -----------------------------
(***************************************************************************)
(* The bookkeeping of effect/observability/OtlpExporter.  The exporter     *)
(* doesn't know the items: it counts how far callers asked to drain        *)
(* (requested), how far the batches it took reach (started), and where     *)
(* each batch in flight starts.  A flush returns once every batch that     *)
(* starts before its target has settled.                                   *)
(*                                                                         *)
(* A failed batch empties the queue and moves started past the items it    *)
(* dropped, but only as far as somebody asked, so offsets and items drift  *)
(* apart.  accepted, sent, lost and flushes are not in the source.  They   *)
(* say which items the offsets stand for, and are the variables of         *)
(* OtlpExporter, which this module refines.                                *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS BatchLimit, MaxQueue, Concurrency, Flushes

ASSUME Constants ==
  /\ BatchLimit \in Nat \ {0}
  /\ MaxQueue \in Nat \ {0}
  /\ Concurrency \in Nat \ {0}

VARIABLES
  accepted,   \* items accepted so far: items are 1..accepted
  head,       \* the queue holds the items head + 1..accepted
  started, requested,
  flying,     \* batches in flight: the items lo + 1..hi, from an offset
  waiters,    \* flushes that wait, each with its target
  flushes,    \* as in OtlpExporter
  sent, lost,
  disabled, closed

vars == <<accepted, head, started, requested, flying, waiters, flushes, sent, lost, disabled, closed>>

Queued == accepted - head
Min(a, b) == IF a < b THEN a ELSE b
Max(a, b) == IF a < b THEN b ELSE a
Batch == [from : Nat, lo : Nat, hi : Nat]
Waiter == [flush : Flushes, target : Nat]
Items(batch) == batch.lo + 1..batch.hi
Flown == UNION {Items(b) : b \in flying}

Init ==
  /\ accepted = 0 /\ head = 0 /\ started = 0 /\ requested = 0
  /\ flying = {} /\ waiters = {}
  /\ flushes = [f \in Flushes |-> [called |-> FALSE, upto |-> 0, returned |-> FALSE]]
  /\ sent = {} /\ lost = {}
  /\ disabled = FALSE /\ closed = FALSE

(* settled() >= target in the source, for the offsets after a step. *)
IsSettled(target, batches, start) ==
  IF batches = {} THEN start >= target ELSE \A b \in batches : b.from >= target

Return(done) ==
  [f \in Flushes |-> IF f \in done THEN [flushes[f] EXCEPT !.returned = TRUE] ELSE flushes[f]]

Notify(batches, start) ==
  LET done == {w \in waiters : IsSettled(w.target, batches, start)} IN
  /\ waiters' = waiters \ done
  /\ flushes' = Return({w.flush : w \in done})

Push ==
  /\ ~closed /\ ~disabled /\ Queued < MaxQueue
  /\ accepted' = accepted + 1
  /\ UNCHANGED <<head, started, requested, flying, waiters, flushes, sent, lost, disabled, closed>>

Take ==
  /\ ~closed /\ ~disabled
  /\ Cardinality(flying) < Concurrency
  /\ requested > started \/ Queued >= BatchLimit
  /\ LET size == Min(BatchLimit, Queued) IN
     /\ flying' = flying \cup {[from |-> started, lo |-> head, hi |-> head + size]}
     /\ head' = head + size
     /\ started' = started + size
  /\ UNCHANGED <<accepted, requested, waiters, flushes, sent, lost, disabled, closed>>

Succeed(b) ==
  /\ b \in flying
  /\ flying' = flying \ {b}
  /\ sent' = sent \cup Items(b)
  /\ Notify(flying \ {b}, started)
  /\ UNCHANGED <<accepted, head, started, requested, lost, disabled, closed>>

Fail(b) ==
  /\ b \in flying
  /\ flying' = flying \ {b}
  /\ lost' = lost \cup Items(b) \cup (head + 1..accepted)
  /\ head' = accepted
  /\ started' = Max(started, requested)
  /\ requested' = Max(started, requested)
  /\ disabled' = TRUE
  /\ Notify(flying \ {b}, Max(started, requested))
  /\ UNCHANGED <<accepted, sent, closed>>

Enable ==
  /\ disabled
  /\ disabled' = FALSE
  /\ UNCHANGED <<accepted, head, started, requested, flying, waiters, flushes, sent, lost, closed>>

Flush(f) ==
  /\ ~flushes[f].called
  /\ LET target == IF closed \/ disabled THEN started ELSE started + Queued
         isReady == closed \/ IsSettled(target, flying, started)
     IN
     /\ requested' = IF closed \/ disabled THEN requested ELSE Max(requested, target)
     /\ waiters' = IF isReady THEN waiters ELSE waiters \cup {[flush |-> f, target |-> target]}
     /\ flushes' = [flushes EXCEPT ![f] = [called |-> TRUE, upto |-> accepted, returned |-> isReady]]
  /\ UNCHANGED <<accepted, head, started, flying, sent, lost, disabled, closed>>

(* Shutdown interrupts what its own flush did not finish in time. *)
Close ==
  /\ ~closed
  /\ closed' = TRUE
  /\ lost' = lost \cup Flown \cup (head + 1..accepted)
  /\ head' = accepted
  /\ flying' = {}
  /\ waiters' = {}
  /\ flushes' = Return({w.flush : w \in waiters})
  /\ UNCHANGED <<accepted, started, requested, sent, disabled>>

Next ==
  \/ Push \/ Take \/ Enable \/ Close
  \/ \E b \in flying : Succeed(b) \/ Fail(b)
  \/ \E f \in Flushes : Flush(f)

Progress == Take \/ \E b \in flying : Succeed(b) \/ Fail(b)

Spec == Init /\ [][Next]_vars
FairSpec == Spec /\ WF_vars(Progress)

(***************************************************************************)
(* Promises.                                                               *)
(***************************************************************************)
EachItemOnce ==
  /\ sent \cap lost = {} /\ sent \cap Flown = {} /\ lost \cap Flown = {}
  /\ \A a, b \in flying : a /= b => Items(a) \cap Items(b) = {}
  /\ (sent \cup lost \cup Flown) \cap (head + 1..accepted) = {}

NothingForgotten == sent \cup lost \cup Flown \cup (head + 1..accepted) = 1..accepted

Bounds ==
  /\ Queued <= MaxQueue
  /\ Cardinality(flying) <= Concurrency
  /\ \A b \in flying : b.hi - b.lo \in 1..BatchLimit

(* An item that a flush waits for lies before its target. *)
WaitsLongEnough ==
  \A w \in waiters :
    /\ \A b \in flying : b.lo < flushes[w.flush].upto => b.from < w.target
    /\ \A i \in head + 1..flushes[w.flush].upto : started + (i - head) <= w.target

(* No flush waits for an offset that nothing will reach. *)
WaitsForSomething ==
  \A w \in waiters : \/ \E b \in flying : b.from < w.target
                     \/ started < w.target /\ w.target <= requested /\ ~disabled

FlushesReturn == \A f \in Flushes : flushes[f].called ~> flushes[f].returned

StatusOf(i) ==
  IF i \in sent THEN "sent" ELSE IF i \in lost THEN "lost" ELSE IF i > head THEN "queued" ELSE "flying"

Exporter == INSTANCE OtlpExporter WITH items <- [i \in 1..accepted |-> StatusOf(i)]

RefinesExporter == Exporter!Spec
=============================================================================
