-------------------------- MODULE OtlpOffsetsProofs --------------------------
(* The offsets keep every promise of OtlpExporter, for any number of items, *)
(* flushes and requests in flight.                                          *)
EXTENDS OtlpOffsets, FiniteSetTheorems, TLAPS

FlushState == [called : BOOLEAN, upto : Nat, returned : BOOLEAN]

TypeOK ==
  /\ accepted \in Nat /\ head \in Nat /\ started \in Nat /\ requested \in Nat
  /\ flying \in SUBSET Batch /\ IsFiniteSet(flying)
  /\ waiters \in SUBSET Waiter
  /\ flushes \in [Flushes -> FlushState]
  /\ sent \in SUBSET Nat /\ lost \in SUBSET Nat
  /\ disabled \in BOOLEAN /\ closed \in BOOLEAN

Queue ==
  /\ head <= accepted /\ accepted - head <= MaxQueue
  /\ closed \/ requested <= started + (accepted - head)
  /\ disabled => head = accepted
  /\ closed => head = accepted /\ flying = {} /\ waiters = {}

Batches ==
  /\ Cardinality(flying) <= Concurrency
  /\ \A b \in flying :
       b.lo < b.hi /\ b.hi <= head /\ b.from < started /\ b.hi - b.lo <= BatchLimit
  /\ \A a, b \in flying : a /= b => a.hi <= b.lo \/ b.hi <= a.lo

Partition ==
  /\ sent \in SUBSET (1..head) /\ lost \in SUBSET (1..head) /\ sent \cap lost = {}
  /\ \A b \in flying : \A i \in Items(b) : i \notin sent /\ i \notin lost
  /\ \A i \in 1..head : i \in sent \/ i \in lost \/ \E b \in flying : i \in Items(b)

Waiting ==
  \A w \in waiters :
    /\ flushes[w.flush].called /\ ~flushes[w.flush].returned
    /\ \A b \in flying : b.lo < flushes[w.flush].upto => b.from < w.target
    /\ head < flushes[w.flush].upto => started + (flushes[w.flush].upto - head) <= w.target
    /\ (\E b \in flying : b.from < w.target) \/ (started < w.target /\ w.target <= requested)
    /\ w.target <= started \/ w.target <= requested

Unique == \A v, w \in waiters : v.flush = w.flush => v = w

Returned ==
  \A f \in Flushes :
    /\ flushes[f].upto <= accepted
    /\ flushes[f].returned => flushes[f].called
    /\ flushes[f].returned => \A i \in 1..flushes[f].upto : i \in sent \/ i \in lost

Inv == TypeOK /\ Queue /\ Batches /\ Partition /\ Waiting /\ Unique /\ Returned

USE Constants

THEOREM InvInit == Init => Inv
  BY FS_EmptySet DEF Init, Inv, TypeOK, Queue, Batches, Partition, Waiting, Unique, Returned, FlushState, Items

(* A waiter that a step wakes waits for no queued item, and for no item that  *)
(* the remaining batches hold.                                                *)
LEMMA Woken ==
  ASSUME Inv, NEW batches \in SUBSET flying, NEW w \in waiters, NEW start \in Nat, start >= started,
         IsSettled(w.target, batches, start), start = started \/ start = Max(started, requested)
  PROVE  /\ start = started => flushes[w.flush].upto <= head
         /\ \A b \in batches : flushes[w.flush].upto <= b.lo
<1> DEFINE upto == flushes[w.flush].upto
<1>1. upto \in Nat /\ w.target \in Nat /\ w.flush \in Flushes
  BY DEF Inv, TypeOK, Waiter, FlushState
<1>2. \A b \in batches : b.from \in Nat /\ b.lo \in Nat /\ b.from < started /\ (b.lo < upto => b.from < w.target)
  BY DEF Inv, TypeOK, Batches, Batch, Waiting
<1>3. ASSUME NEW b \in batches PROVE upto <= b.lo
  BY <1>1, <1>2, <1>3 DEF IsSettled
<1>4. ASSUME start = started PROVE upto <= head
  <2> SUFFICES ASSUME head < upto PROVE FALSE
    BY <1>1 DEF Inv, TypeOK
  <2>1. started + (upto - head) <= w.target
    BY DEF Inv, Waiting
  <2>2. started < w.target
    BY <2>1, <1>1 DEF Inv, TypeOK
  <2>3. CASE batches = {}
    BY <2>2, <2>3, <1>4, <1>1 DEF IsSettled, Inv, TypeOK
  <2>4. CASE batches /= {}
    <3>1. PICK b \in batches : TRUE
      BY <2>4
    <3>2. b.from >= w.target
      BY <2>4, <3>1 DEF IsSettled
    <3> QED BY <3>1, <3>2, <2>2, <1>1, <1>2 DEF Inv, TypeOK
  <2> QED BY <2>3, <2>4
<1> QED BY <1>3, <1>4

LEMMA PushInv == Inv /\ Push => Inv'
<1> SUFFICES ASSUME Inv, Push PROVE Inv'
  OBVIOUS
<1> USE DEF Inv, Push
<1>1. TypeOK'
  BY DEF TypeOK
<1>2. Queue' /\ Batches'
  BY DEF TypeOK, Queue, Batches, Queued
<1>3. Partition' /\ Unique'
  BY DEF Partition, Unique, Items
<1>4. Waiting'
  BY DEF Waiting
<1>5. Returned'
  BY DEF Returned, TypeOK, FlushState
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5

LEMMA TakeInv == Inv /\ Take => Inv'
<1> SUFFICES ASSUME Inv, Take PROVE Inv'
  OBVIOUS
<1> USE DEF Inv
<1> DEFINE size == Min(BatchLimit, Queued)
           new == [from |-> started, lo |-> head, hi |-> head + size]
<1>1. /\ size \in Nat /\ 0 < size /\ size <= BatchLimit /\ size <= accepted - head
      /\ head' = head + size /\ started' = started + size /\ flying' = flying \cup {new}
  BY DEF Take, TypeOK, Queue, Min, Queued
<1>2. new \in Batch /\ new.from = started /\ new.lo = head /\ new.hi = head + size
  BY <1>1 DEF Batch, TypeOK
<1>3. new \notin flying
  BY <1>2 DEF Batches, TypeOK
<1>4. IsFiniteSet(flying') /\ Cardinality(flying') = Cardinality(flying) + 1
  BY <1>1, <1>3, FS_AddElement DEF TypeOK
<1>5. UNCHANGED <<accepted, requested, waiters, flushes, sent, lost, disabled, closed>> /\ ~closed /\ ~disabled
  BY DEF Take
<1>6. TypeOK'
  BY <1>1, <1>2, <1>4, <1>5 DEF TypeOK
<1>7. Queue'
  BY <1>1, <1>5 DEF TypeOK, Queue
<1>8. Batches'
  <2>1. Cardinality(flying') <= Concurrency
    BY <1>4, FS_CardinalityType DEF Take, TypeOK
  <2>2. ASSUME NEW b \in flying'
        PROVE  b.lo < b.hi /\ b.hi <= head' /\ b.from < started' /\ b.hi - b.lo <= BatchLimit
    <3>1. CASE b \in flying
      BY <3>1, <1>1 DEF Batches, TypeOK, Batch
    <3>2. CASE b = new
      BY <3>2, <1>1, <1>2 DEF TypeOK
    <3> QED BY <2>2, <3>1, <3>2, <1>1
  <2>3. ASSUME NEW a \in flying', NEW b \in flying', a /= b PROVE a.hi <= b.lo \/ b.hi <= a.lo
    BY <2>3, <1>1, <1>2 DEF Batches, TypeOK
  <2> QED BY <2>1, <2>2, <2>3 DEF Batches
<1>9. Partition'
  <2>1. Items(new) = head + 1..head + size
    BY <1>2 DEF Items
  <2>2. ASSUME NEW i \in 1..head' PROVE i \in 1..head \/ i \in Items(new)
    BY <2>1, <1>1 DEF TypeOK
  <2>3. \A i \in Items(new) : i \notin sent /\ i \notin lost
    BY <2>1, <1>1 DEF Partition, TypeOK
  <2>4. sent \in SUBSET (1..head') /\ lost \in SUBSET (1..head')
    BY <1>1 DEF Partition, TypeOK
  <2> QED BY <2>2, <2>3, <2>4, <1>1, <1>5 DEF Partition
<1>10. Waiting'
  <2> SUFFICES ASSUME NEW w \in waiters
               PROVE  /\ flushes[w.flush].called /\ ~flushes[w.flush].returned
                      /\ \A b \in flying' : b.lo < flushes[w.flush].upto => b.from < w.target
                      /\ head' < flushes[w.flush].upto => started' + (flushes[w.flush].upto - head') <= w.target
                      /\ (\E b \in flying' : b.from < w.target) \/ (started' < w.target /\ w.target <= requested')
                      /\ w.target <= started' \/ w.target <= requested'
    BY <1>5 DEF Waiting
  <2> DEFINE upto == flushes[w.flush].upto
  <2>1. upto \in Nat /\ w.target \in Nat
    BY DEF TypeOK, Waiter, FlushState
  <2>2. flushes[w.flush].called /\ ~flushes[w.flush].returned
    BY DEF Waiting
  <2>3. head < upto => started + (upto - head) <= w.target
    BY DEF Waiting
  <2>4. ASSUME NEW b \in flying', b.lo < upto PROVE b.from < w.target
    BY <2>1, <2>3, <2>4, <1>1, <1>2 DEF Waiting, TypeOK
  <2>5. head' < upto => started' + (upto - head') <= w.target
    BY <2>1, <2>3, <1>1 DEF TypeOK
  <2>6. \E b \in flying' : b.from < w.target
    BY <1>1, <1>2 DEF Waiting
  <2>7. w.target <= started' \/ w.target <= requested'
    BY <2>1, <1>1, <1>5 DEF Waiting, TypeOK
  <2> QED BY <2>2, <2>4, <2>5, <2>6, <2>7
<1>11. Unique' /\ Returned'
  BY <1>5 DEF Unique, Returned
<1> QED BY <1>6, <1>7, <1>8, <1>9, <1>10, <1>11

(* What Succeed and Fail share: b leaves, its items settle, and so does the    *)
(* rest of the queue when start moves.                                        *)
LEMMA SettleInv ==
  ASSUME Inv, NEW b \in flying, NEW start \in Nat,
         flying' = flying \ {b}, accepted' = accepted, closed' = closed,
         started' = start, sent' \in SUBSET Nat, lost' \in SUBSET Nat, disabled' \in BOOLEAN,
         Notify(flying \ {b}, start),
         sent' \cup lost' = sent \cup lost \cup Items(b) \cup (head + 1..head'),
         sent' \cap lost' = {},
         \/ /\ start = started /\ head' = head /\ requested' = requested /\ disabled' = disabled
         \/ /\ start = Max(started, requested) /\ head' = accepted /\ requested' = start
  PROVE  Inv'
<1> USE DEF Inv
<1> DEFINE rest == flying \ {b}
           done == {w \in waiters : IsSettled(w.target, rest, start)}
<1>1. /\ waiters' = waiters \ done
      /\ \A f \in Flushes : flushes'[f] = IF f \in {w.flush : w \in done} THEN [flushes[f] EXCEPT !.returned = TRUE] ELSE flushes[f]
      /\ flushes' \in [Flushes -> FlushState]
  BY DEF Notify, Return, TypeOK, FlushState
<1>2. /\ start >= started /\ head' \in Nat /\ head <= head' /\ head' <= accepted
      /\ requested' \in Nat /\ (start = started \/ start = Max(started, requested))
  BY DEF TypeOK, Queue, Max
<1>3. IsFiniteSet(rest) /\ Cardinality(rest) = Cardinality(flying) - 1 /\ Cardinality(flying) \in Nat
  BY FS_RemoveElement, FS_CardinalityType DEF TypeOK
<1>4. TypeOK'
  BY <1>1, <1>2, <1>3 DEF TypeOK
<1>5. Queue'
  <2>1. ~closed
    BY DEF Queue
  <2> QED BY <2>1, <1>2 DEF TypeOK, Queue, Max
<1>6. Batches'
  <2>1. Cardinality(rest) <= Concurrency
    BY <1>3 DEF Batches
  <2>2. ASSUME NEW c \in rest
        PROVE  c.lo < c.hi /\ c.hi <= head' /\ c.from < start /\ c.hi - c.lo <= BatchLimit
    BY <1>2 DEF Batches, TypeOK, Batch
  <2> QED BY <2>1, <2>2 DEF Batches
<1>7. Partition'
  <2>1. Items(b) \in SUBSET (1..head)
    BY DEF Items, Batches, TypeOK, Batch
  <2>2. sent' \in SUBSET (1..head') /\ lost' \in SUBSET (1..head')
    BY <2>1, <1>2 DEF Partition, TypeOK
  <2>3. ASSUME NEW c \in rest, NEW i \in Items(c) PROVE i \notin sent' /\ i \notin lost'
    <3>1. i \notin Items(b)
      BY DEF Items, Batches, TypeOK, Batch
    <3>2. i \notin sent /\ i \notin lost /\ i \notin head + 1..head'
      BY <1>2 DEF Items, Partition, Batches, TypeOK, Batch
    <3> QED BY <3>1, <3>2
  <2>4. ASSUME NEW i \in 1..head' PROVE i \in sent' \/ i \in lost' \/ \E c \in rest : i \in Items(c)
    <3>1. i \in 1..head \/ i \in head + 1..head'
      BY <1>2 DEF TypeOK
    <3>2. i \in 1..head => i \in sent \/ i \in lost \/ \E c \in flying : i \in Items(c)
      BY DEF Partition
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>2, <2>3, <2>4 DEF Partition
<1>8. Unique'
  BY <1>1 DEF Unique
<1>9. Waiting'
  <2> SUFFICES ASSUME NEW w \in waiters'
               PROVE  /\ flushes'[w.flush].called /\ ~flushes'[w.flush].returned
                      /\ \A c \in rest : c.lo < flushes'[w.flush].upto => c.from < w.target
                      /\ head' < flushes'[w.flush].upto => start + (flushes'[w.flush].upto - head') <= w.target
                      /\ (\E c \in rest : c.from < w.target) \/ (start < w.target /\ w.target <= requested')
                      /\ w.target <= start \/ w.target <= requested'
    BY DEF Waiting
  <2>1. w \in waiters /\ ~IsSettled(w.target, rest, start) /\ w.flush \in Flushes /\ w.target \in Nat
    BY <1>1 DEF TypeOK, Waiter
  <2>2. w.flush \notin {v.flush : v \in done}
    BY <2>1 DEF Unique
  <2>3. flushes'[w.flush] = flushes[w.flush] /\ flushes[w.flush].upto \in Nat /\ flushes[w.flush].upto <= accepted
    BY <2>1, <2>2, <1>1 DEF TypeOK, FlushState, Returned
  <2>4. /\ flushes[w.flush].called /\ ~flushes[w.flush].returned
        /\ \A c \in rest : c.lo < flushes[w.flush].upto => c.from < w.target
        /\ head < flushes[w.flush].upto => started + (flushes[w.flush].upto - head) <= w.target
        /\ w.target <= started \/ w.target <= requested
    BY <2>1 DEF Waiting
  <2>5. head' < flushes[w.flush].upto => start + (flushes[w.flush].upto - head') <= w.target
    BY <2>3, <2>4, <1>2 DEF TypeOK
  <2>6. (\E c \in rest : c.from < w.target) \/ (start < w.target /\ w.target <= requested')
    <3>1. CASE rest = {}
      <4>1. start < w.target
        BY <3>1, <2>1 DEF IsSettled
      <4> QED BY <4>1, <2>1, <2>4, <1>2 DEF Max, TypeOK
    <3>2. CASE rest /= {}
      BY <3>2, <2>1 DEF IsSettled, TypeOK, Batch
    <3> QED BY <3>1, <3>2
  <2>7. w.target <= start \/ w.target <= requested'
    BY <2>1, <2>4, <1>2 DEF Max, TypeOK
  <2> QED BY <2>3, <2>4, <2>5, <2>6, <2>7
<1>10. Returned'
  <2> SUFFICES ASSUME NEW f \in Flushes
               PROVE  /\ flushes'[f].upto <= accepted
                      /\ flushes'[f].returned => flushes'[f].called
                      /\ flushes'[f].returned => \A i \in 1..flushes'[f].upto : i \in sent' \/ i \in lost'
    BY DEF Returned
  <2>1. CASE f \notin {w.flush : w \in done}
    BY <2>1, <1>1 DEF Returned
  <2>2. CASE f \in {w.flush : w \in done}
    <3>1. PICK w \in done : w.flush = f
      BY <2>2
    <3>2. w \in waiters /\ IsSettled(w.target, rest, start)
      BY <3>1
    <3>3. /\ flushes'[f].upto = flushes[f].upto /\ flushes'[f].called = flushes[f].called
          /\ flushes[f].called /\ flushes[f].upto \in Nat /\ flushes[f].upto <= accepted
      BY <2>2, <3>1, <3>2, <1>1 DEF TypeOK, FlushState, Waiting, Returned
    <3>4. /\ start = started => flushes[f].upto <= head
          /\ \A c \in rest : flushes[f].upto <= c.lo
      BY <3>1, <3>2, <1>2, Woken, rest \in SUBSET flying
    <3>5. ASSUME NEW i \in 1..flushes[f].upto PROVE i \in sent' \/ i \in lost'
      <4>1. i \in 1..head'
        BY <3>3, <3>4, <1>2 DEF TypeOK
      <4>2. \A c \in rest : i \notin Items(c)
        BY <3>3, <3>4 DEF Items, TypeOK, Batch
      <4> QED BY <4>1, <4>2, <1>7 DEF Partition
    <3> QED BY <3>3, <3>5
  <2> QED BY <2>1, <2>2
<1> QED BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10

LEMMA ItemsApart == ASSUME Inv, NEW b \in flying
                    PROVE  /\ Items(b) \in SUBSET (1..head)
                           /\ Items(b) \cap sent = {} /\ Items(b) \cap lost = {}
  BY DEF Inv, Items, Batches, TypeOK, Batch, Partition

LEMMA SucceedInv == ASSUME Inv, NEW b \in flying, Succeed(b) PROVE Inv'
<1>1. head + 1..head' = {}
  BY DEF Succeed, Inv, TypeOK
<1>2. sent' \cup lost' = sent \cup lost \cup Items(b) \cup (head + 1..head') /\ sent' \cap lost' = {}
  BY <1>1, ItemsApart DEF Succeed, Inv, Partition
<1>3. sent' \in SUBSET Nat /\ lost' \in SUBSET Nat
  BY ItemsApart DEF Succeed, Inv, TypeOK
<1> QED BY <1>2, <1>3, SettleInv DEF Succeed, Inv, TypeOK

LEMMA FailInv == ASSUME Inv, NEW b \in flying, Fail(b) PROVE Inv'
<1>1. sent \cap (head + 1..accepted) = {}
  BY DEF Inv, Partition, TypeOK
<1>2. sent' \cup lost' = sent \cup lost \cup Items(b) \cup (head + 1..head') /\ sent' \cap lost' = {}
  BY <1>1, ItemsApart DEF Fail, Inv, Partition
<1>3. sent' \in SUBSET Nat /\ lost' \in SUBSET Nat
  BY ItemsApart DEF Fail, Inv, TypeOK
<1>4. Max(started, requested) \in Nat
  BY DEF Max, Inv, TypeOK
<1> QED BY <1>2, <1>3, <1>4, SettleInv DEF Fail, Inv, TypeOK

LEMMA FlushInv == ASSUME Inv, NEW f \in Flushes, Flush(f) PROVE Inv'
<1> USE DEF Inv
<1> DEFINE target == IF closed \/ disabled THEN started ELSE started + Queued
           isReady == closed \/ IsSettled(target, flying, started)
           w == [flush |-> f, target |-> target]
<1>1. target \in Nat /\ started <= target /\ target >= started + (accepted - head)
  BY DEF TypeOK, Queue, Queued
<1>2. /\ requested' = IF closed \/ disabled THEN requested ELSE Max(requested, target)
      /\ waiters' = IF isReady THEN waiters ELSE waiters \cup {w}
      /\ flushes' = [flushes EXCEPT ![f] = [called |-> TRUE, upto |-> accepted, returned |-> isReady]]
      /\ UNCHANGED <<accepted, head, started, flying, sent, lost, disabled, closed>>
  BY DEF Flush
<1>3. isReady \in BOOLEAN
  BY DEF TypeOK, IsSettled
<1>4. TypeOK'
  <2>1. requested' \in Nat
    BY <1>1, <1>2 DEF TypeOK, Max
  <2>2. waiters' \in SUBSET Waiter
    BY <1>1, <1>2 DEF TypeOK, Waiter
  <2>3. flushes' \in [Flushes -> FlushState]
    BY <1>2, <1>3 DEF TypeOK, FlushState
  <2> QED BY <2>1, <2>2, <2>3, <1>2 DEF TypeOK
<1>5. Queue'
  BY <1>1, <1>2 DEF Queue, TypeOK, Max, Queued
<1>6. Batches' /\ Partition'
  BY <1>2 DEF Batches, Partition
<1>7. \A v \in waiters : v.flush /= f /\ v.flush \in Flushes /\ v.target \in Nat
  BY DEF Flush, Waiting, TypeOK, Waiter
<1>8. Unique'
  BY <1>2, <1>7 DEF Unique
<1>9. \A g \in Flushes : flushes'[g] = IF g = f THEN [called |-> TRUE, upto |-> accepted, returned |-> isReady] ELSE flushes[g]
  BY <1>2 DEF TypeOK
<1>10. Waiting'
  <2> SUFFICES ASSUME NEW v \in waiters'
               PROVE  /\ flushes'[v.flush].called /\ ~flushes'[v.flush].returned
                      /\ \A b \in flying : b.lo < flushes'[v.flush].upto => b.from < v.target
                      /\ head < flushes'[v.flush].upto => started + (flushes'[v.flush].upto - head) <= v.target
                      /\ (\E b \in flying : b.from < v.target) \/ (started < v.target /\ v.target <= requested')
                      /\ v.target <= started \/ v.target <= requested'
    BY <1>2 DEF Waiting
  <2>1. CASE v \in waiters
    <3>1. flushes'[v.flush] = flushes[v.flush]
      BY <2>1, <1>7, <1>9
    <3>2. requested <= requested' /\ requested' \in Nat
      BY <1>1, <1>2, <1>4 DEF TypeOK, Max
    <3> QED BY <2>1, <3>1, <3>2, <1>7 DEF Waiting, TypeOK
  <2>2. CASE v \notin waiters
    <3>1. v = w /\ ~isReady /\ v.flush = f /\ v.target = target
      BY <2>2, <1>2
    <3>2. flushes'[f].called /\ ~flushes'[f].returned /\ flushes'[f].upto = accepted
      BY <3>1, <1>9
    <3>3. \A b \in flying : b.from < target
      BY <1>1 DEF Batches, TypeOK, Batch
    <3>4. (\E b \in flying : b.from < target) \/ (started < target /\ target <= requested')
      <4>1. CASE flying = {}
        BY <4>1, <3>1, <1>1, <1>2 DEF IsSettled, TypeOK, Max
      <4>2. CASE flying /= {}
        BY <4>2, <3>3
      <4> QED BY <4>1, <4>2
    <3>5. target <= started \/ target <= requested'
      BY <1>1, <1>2 DEF TypeOK, Max
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <1>1
  <2> QED BY <2>1, <2>2
<1>11. Returned'
  <2>1. ASSUME isReady PROVE \A i \in 1..accepted : i \in sent \/ i \in lost
    <3>1. flying = {} /\ head = accepted
      <4>1. CASE closed
        BY <4>1 DEF Queue
      <4>2. CASE ~closed
        <5>1. flying = {}
          BY <4>2, <2>1, <1>1 DEF IsSettled, Batches, TypeOK, Batch
        <5> QED BY <4>2, <2>1, <5>1, <1>1 DEF IsSettled, TypeOK, Queue
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1 DEF Partition
  <2> QED BY <2>1, <1>2, <1>9 DEF Returned, TypeOK
<1> QED BY <1>4, <1>5, <1>6, <1>8, <1>10, <1>11

LEMMA CloseInv == Inv /\ Close => Inv'
<1> SUFFICES ASSUME Inv, Close PROVE Inv'
  OBVIOUS
<1> USE DEF Inv
<1>1. /\ flushes' \in [Flushes -> FlushState]
      /\ \A f \in Flushes : /\ flushes'[f].upto = flushes[f].upto /\ flushes'[f].called = flushes[f].called
                            /\ flushes'[f].returned => flushes[f].returned \/ flushes[f].called
  BY DEF Close, Return, TypeOK, FlushState, Waiting
<1>2. sent' = sent /\ lost' = lost \cup Flown \cup (head + 1..accepted) /\ head' = accepted /\ flying' = {} /\ waiters' = {}
  BY DEF Close
<1>3. Flown \in SUBSET (1..head) /\ Flown \cap sent = {}
  BY ItemsApart DEF Flown
<1>4. \A i \in 1..accepted : i \in sent' \/ i \in lost'
  <2> TAKE i \in 1..accepted
  <2>1. i \in 1..head \/ i \in head + 1..accepted
    BY DEF TypeOK
  <2> QED BY <2>1, <1>2 DEF Partition, Flown
<1>5. TypeOK'
  BY <1>1, <1>2, <1>3, FS_EmptySet DEF TypeOK, Close
<1>6. Queue'
  BY DEF Queue, Close, TypeOK
<1>7. Batches'
  BY <1>2, FS_EmptySet DEF Batches
<1>8. Partition'
  BY <1>2, <1>3, <1>4 DEF Partition, TypeOK, Queue, Close
<1>9. Waiting' /\ Unique'
  BY <1>2 DEF Waiting, Unique
<1>10. Returned'
  BY <1>1, <1>4 DEF Returned, TypeOK, FlushState, Close
<1> QED BY <1>5, <1>6, <1>7, <1>8, <1>9, <1>10

LEMMA EnableInv == Inv /\ Enable => Inv'
  BY DEF Enable, Inv, TypeOK, Queue, Batches, Partition, Waiting, Unique, Returned

LEMMA StepInv == Inv /\ [Next]_vars => Inv'
<1>1. Inv /\ UNCHANGED vars => Inv'
  BY DEF vars, Inv, TypeOK, Queue, Batches, Partition, Waiting, Unique, Returned
<1> QED BY <1>1, PushInv, TakeInv, SucceedInv, FailInv, FlushInv, CloseInv, EnableInv DEF Next

THEOREM Inductive == Spec => []Inv
  BY InvInit, StepInv, PTL DEF Spec

THEOREM Safety == Spec => [](EachItemOnce /\ NothingForgotten /\ Bounds /\ WaitsLongEnough /\ WaitsForSomething)
<1>1. Inv => EachItemOnce /\ NothingForgotten
  <2> SUFFICES ASSUME Inv PROVE EachItemOnce /\ NothingForgotten
    OBVIOUS
  <2>1. Flown \in SUBSET (1..head) /\ Flown \cap sent = {} /\ Flown \cap lost = {}
    BY ItemsApart DEF Flown
  <2>2. sent \cap lost = {} /\ sent \in SUBSET (1..head) /\ lost \in SUBSET (1..head)
    BY DEF Inv, Partition
  <2>3. 1..head \in SUBSET (sent \cup lost \cup Flown)
    BY DEF Inv, Partition, Flown
  <2>4. \A a, b \in flying : a /= b => Items(a) \cap Items(b) = {}
    BY DEF Inv, Batches, Items, TypeOK, Batch
  <2>5. 1..head \cup (head + 1..accepted) = 1..accepted /\ (1..head) \cap (head + 1..accepted) = {}
    BY DEF Inv, TypeOK, Queue
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF EachItemOnce, NothingForgotten
<1>2. Inv => Bounds
  BY DEF Inv, Bounds, Queued, Queue, Batches, TypeOK, Batch
<1>3. Inv => WaitsLongEnough
  BY DEF Inv, WaitsLongEnough, Waiting, TypeOK, Waiter, FlushState
<1>4. Inv => WaitsForSomething
  <2> SUFFICES ASSUME Inv, NEW w \in waiters, ~\E b \in flying : b.from < w.target
               PROVE  started < w.target /\ w.target <= requested /\ ~disabled
    BY DEF WaitsForSomething
  <2>1. started < w.target /\ w.target <= requested
    BY DEF Inv, Waiting
  <2>2. w.target \in Nat
    BY DEF Inv, TypeOK, Waiter
  <2> QED BY <2>1, <2>2 DEF Inv, TypeOK, Queue
<1> QED BY <1>1, <1>2, <1>3, <1>4, Inductive, PTL

(***************************************************************************)
(* The offsets refine the promises.                                        *)
(***************************************************************************)
LEMMA StatusLemma ==
  /\ Exporter!Status = {"queued", "flying", "sent", "lost"} /\ Exporter!Settled = {"sent", "lost"}
  BY DEF Exporter!Status, Exporter!Settled

LEMMA InvStatus ==
  ASSUME Inv, NEW i \in 1..accepted
  PROVE  /\ StatusOf(i) \in Exporter!Status
         /\ StatusOf(i) \in Exporter!Settled <=> i \in sent \/ i \in lost
         /\ StatusOf(i) = "queued" <=> i > head
  BY StatusLemma DEF StatusOf, Inv, Partition, TypeOK

(* Settled items stay settled, and a batch in flight never goes back to the queue. *)
LEMMA Forward ==
  Inv /\ [Next]_vars => /\ accepted' \in {accepted, accepted + 1} /\ head <= head'
                       /\ sent \in SUBSET sent' /\ lost \in SUBSET lost'
<1> SUFFICES ASSUME Inv, [Next]_vars
             PROVE  /\ accepted' \in {accepted, accepted + 1} /\ head <= head'
                    /\ sent \in SUBSET sent' /\ lost \in SUBSET lost'
  OBVIOUS
<1> USE DEF Inv, TypeOK, Queue
<1>1. CASE Push BY <1>1 DEF Push
<1>2. CASE Take BY <1>2 DEF Take, Min, Queued
<1>3. CASE Enable BY <1>3 DEF Enable
<1>4. CASE Close BY <1>4 DEF Close
<1>5. ASSUME NEW b \in flying, Succeed(b) \/ Fail(b)
      PROVE  /\ accepted' \in {accepted, accepted + 1} /\ head <= head'
             /\ sent \in SUBSET sent' /\ lost \in SUBSET lost'
  BY <1>5 DEF Succeed, Fail
<1>6. ASSUME NEW f \in Flushes, Flush(f)
      PROVE  /\ accepted' \in {accepted, accepted + 1} /\ head <= head'
             /\ sent \in SUBSET sent' /\ lost \in SUBSET lost'
  BY <1>6 DEF Flush
<1>7. CASE UNCHANGED vars BY <1>7 DEF vars
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Next

LEMMA FlushesMove ==
  ASSUME Inv, [Next]_vars, NEW f \in Flushes
  PROVE  \/ flushes'[f] = flushes[f]
         \/ /\ ~flushes[f].called /\ flushes'[f].called
            /\ flushes'[f].upto = accepted /\ flushes'[f].returned \in BOOLEAN
         \/ /\ flushes[f].called /\ ~flushes[f].returned
            /\ flushes'[f] = [flushes[f] EXCEPT !.returned = TRUE]
<1> USE DEF Inv, TypeOK
<1>1. ASSUME NEW done \in SUBSET waiters, flushes' = Return({w.flush : w \in done})
      PROVE  \/ flushes'[f] = flushes[f]
             \/ /\ flushes[f].called /\ ~flushes[f].returned
                /\ flushes'[f] = [flushes[f] EXCEPT !.returned = TRUE]
  BY <1>1 DEF Return, Waiting
<1>2. CASE Push \/ Take \/ Enable \/ UNCHANGED vars
  BY <1>2 DEF Push, Take, Enable, vars
<1>3. CASE Close
  BY <1>3, <1>1, waiters \in SUBSET waiters DEF Close
<1>4. ASSUME NEW b \in flying, Succeed(b) \/ Fail(b)
      PROVE  \E done \in SUBSET waiters : flushes' = Return({w.flush : w \in done})
  BY <1>4 DEF Succeed, Fail, Notify
<1>5. ASSUME NEW g \in Flushes, Flush(g)
      PROVE  \/ flushes'[f] = flushes[f]
             \/ /\ ~flushes[f].called /\ flushes'[f].called
                /\ flushes'[f].upto = accepted /\ flushes'[f].returned \in BOOLEAN
  <2>1. (closed \/ IsSettled(IF closed \/ disabled THEN started ELSE started + Queued, flying, started)) \in BOOLEAN
    BY DEF IsSettled
  <2>2. CASE f = g
    BY <1>5, <2>1, <2>2 DEF Flush
  <2>3. CASE f /= g
    BY <1>5, <2>3 DEF Flush
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Next

THEOREM Refinement == Spec => RefinesExporter
<1> DEFINE items == [i \in 1..accepted |-> StatusOf(i)]
<1>1. Init => Exporter!Init
  BY DEF Init, Exporter!Init
<1>2. Inv /\ Inv' /\ [Next]_vars => [Exporter!Next]_(Exporter!vars)
  <2> SUFFICES ASSUME Inv, Inv', [Next]_vars PROVE Exporter!Next
    OBVIOUS
  <2>1. accepted \in Nat /\ accepted' \in Nat /\ accepted <= accepted' /\ head \in Nat /\ head' \in Nat /\ head <= head'
    BY Forward DEF Inv, TypeOK
  <2>2. ASSUME NEW i \in 1..accepted'
        PROVE  /\ StatusOf(i)' \in Exporter!Status
               /\ StatusOf(i)' \in Exporter!Settled <=> i \in sent' \/ i \in lost'
    <3>1. sent' \in SUBSET (1..head') /\ lost' \in SUBSET (1..head') /\ i \in Nat
      BY <2>1 DEF Inv, Partition
    <3> QED BY <2>1, <3>1, StatusLemma DEF StatusOf
  <2>3. /\ items' \in [1..accepted' -> Exporter!Status] /\ Len(items) = accepted
        /\ \A i \in 1..accepted' : items'[i] = StatusOf(i)'
        /\ \A i \in 1..accepted : items[i] = StatusOf(i)
    <3>1. items' = [i \in 1..accepted' |-> StatusOf(i)']
      OBVIOUS
    <3>2. items' \in [1..accepted' -> Exporter!Status]
      BY <3>1, <2>2
    <3>3. Len(items) = accepted
      BY <2>1
    <3> QED BY <3>1, <3>2, <3>3
  <2>4. ASSUME NEW i \in 1..accepted PROVE Exporter!Reaches(StatusOf(i), StatusOf(i)')
    <3>1. i \in 1..accepted'
      BY <2>1
    <3>2. StatusOf(i) = "sent" => StatusOf(i)' = "sent"
      BY Forward DEF StatusOf
    <3>3. StatusOf(i) = "lost" => StatusOf(i)' = "lost"
      <4>1. i \in lost => i \in lost' /\ i \notin sent'
        BY Forward DEF Inv, Partition
      <4> QED BY <4>1 DEF StatusOf
    <3>4. StatusOf(i) = "flying" => StatusOf(i)' \in {"flying", "sent", "lost"}
      BY <2>1 DEF StatusOf
    <3>5. StatusOf(i) \in {"queued", "flying", "sent", "lost"}
      BY DEF StatusOf
    <3> QED BY <3>2, <3>3, <3>4, <3>5 DEF Exporter!Reaches, Exporter!Settled
  <2>5. Exporter!ItemsMove
    <3>1. items' \in [1..Len(items) + 0 -> Exporter!Status] \/ items' \in [1..Len(items) + 1 -> Exporter!Status]
      BY <2>1, <2>3, Forward
    <3> QED BY <2>1, <2>3, <2>4, <3>1 DEF Exporter!ItemsMove
  <2>6. flushes' \in [Flushes -> [called : BOOLEAN, upto : 0..Len(items), returned : BOOLEAN]]
    <3>1. ASSUME NEW f \in Flushes PROVE flushes'[f].upto \in 0..accepted
      BY FlushesMove, <2>1 DEF Inv, TypeOK, FlushState, Returned
    <3> QED BY <3>1, <2>3 DEF Inv, TypeOK, FlushState
  <2>7. \A f \in Flushes : Exporter!FlushMoves(f)
    BY <2>3, FlushesMove DEF Exporter!FlushMoves
  <2>8. ASSUME NEW f \in Flushes, flushes'[f].returned, NEW i \in 1..flushes'[f].upto
        PROVE  items'[i] \in Exporter!Settled
    <3>1. flushes'[f].upto \in Nat /\ flushes'[f].upto <= accepted' /\ (i \in sent' \/ i \in lost')
      BY <2>8 DEF Inv, TypeOK, Returned, FlushState
    <3>2. i \in 1..accepted'
      BY <3>1, <2>1
    <3> QED BY <3>1, <3>2, <2>2, <2>3
  <2> QED BY <2>5, <2>6, <2>7, <2>8 DEF Exporter!Next
<1> QED BY <1>1, <1>2, Inductive, PTL DEF Spec, RefinesExporter, Exporter!Spec
=============================================================================
