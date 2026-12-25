-------------------------- MODULE AsyncResultProofs --------------------------
EXTENDS AsyncResult, TLAPS

LEMMA Shapes ==
  ASSUME NEW A, NEW E, NEW Time, NEW r \in Results(A, E, Time)
  PROVE  \/ \E w \in BOOLEAN: r = Initial(w)
         \/ r \in Successes(A, Time)
         \/ \E e \in E, w \in BOOLEAN, p \in Successes(A, Time) \cup {None}: r = Failure(e, w, p)
<1>1. CASE r \in Initials
  <2>1. r = Initial(r.waiting) /\ r.waiting \in BOOLEAN
    BY <1>1 DEF Initials, Initial
  <2> QED BY <2>1
<1>2. CASE r \in Failures(A, E, Time)
  <2>1. /\ r = Failure(r.cause, r.waiting, r.previous)
        /\ r.cause \in E /\ r.waiting \in BOOLEAN /\ r.previous \in Successes(A, Time) \cup {None}
    BY <1>2 DEF Failures, Failure
  <2> QED BY <2>1
<1> QED BY <1>1, <1>2 DEF Results

LEMMA Tags ==
  /\ \A w: Initial(w).tag = "Initial"
  /\ \A v, w, t: /\ Success(v, w, t).tag = "Success"
                 /\ Success(v, w, t).value = v
                 /\ Success(v, w, t).waiting = w
                 /\ Success(v, w, t).time = t
  /\ \A e, w, p: /\ Failure(e, w, p).tag = "Failure"
                 /\ Failure(e, w, p).cause = e
                 /\ Failure(e, w, p).waiting = w
                 /\ Failure(e, w, p).previous = p
  /\ None.tag = "None"
  BY DEF Initial, Success, Failure, None

LEMMA SuccessShape ==
  ASSUME NEW A, NEW Time, NEW s \in Successes(A, Time)
  PROVE  /\ s = Success(s.value, s.waiting, s.time)
         /\ s.tag = "Success" /\ s # None
         /\ s.value \in A /\ s.waiting \in BOOLEAN /\ s.time \in Time
  BY DEF Successes, Success, None

THEOREM MapIdentity ==
  ASSUME NEW A, NEW E, NEW Time, NEW r \in Results(A, E, Time)
  PROVE  Map([a \in A |-> a], r) = r
<1>1. \A s \in Successes(A, Time): MapSuccess([a \in A |-> a], s) = s
  BY SuccessShape DEF MapSuccess
<1> QED BY <1>1, Shapes, SuccessShape, Tags DEF Map

THEOREM MapComposition ==
  ASSUME NEW A, NEW B, NEW C, NEW E, NEW Time, NEW r \in Results(A, E, Time),
         NEW f \in [A -> B], NEW g \in [B -> C]
  PROVE  Map(g, Map(f, r)) = Map([a \in A |-> g[f[a]]], r)
<1>1. \A s \in Successes(A, Time):
        /\ MapSuccess(f, s).tag = "Success" /\ MapSuccess(f, s) # None
        /\ MapSuccess(g, MapSuccess(f, s)) = MapSuccess([a \in A |-> g[f[a]]], s)
  BY SuccessShape, Tags DEF MapSuccess
<1> QED BY <1>1, Shapes, SuccessShape, Tags DEF Map

THEOREM MapTyped ==
  ASSUME NEW A, NEW B, NEW E, NEW Time, NEW r \in Results(A, E, Time), NEW f \in [A -> B]
  PROVE  Map(f, r) \in Results(B, E, Time)
<1>1. \A s \in Successes(A, Time): MapSuccess(f, s) \in Successes(B, Time)
  BY SuccessShape DEF MapSuccess, Successes, Success
<1> QED BY <1>1, Shapes, SuccessShape, Tags DEF Map, Results, Initials, Failures, Initial, Failure

THEOREM MapIsFlatMap ==
  ASSUME NEW A, NEW B, NEW E, NEW Time, NEW r \in Results(A, E, Time), NEW f \in [A -> B]
  PROVE  Map(f, r) = FlatMap([s \in Successes(A, Time) |-> MapSuccess(f, s)], r)
<1>1. \A s \in Successes(A, Time): OnlySuccess(MapSuccess(f, s)) = MapSuccess(f, s)
  BY Tags DEF MapSuccess, OnlySuccess
<1> QED BY <1>1, Shapes, SuccessShape, Tags DEF Map, FlatMap

THEOREM FlatMapLeftIdentity ==
  ASSUME NEW A, NEW Time, NEW s \in Successes(A, Time), NEW f
  PROVE  FlatMap(f, s) = f[s]
  BY SuccessShape DEF FlatMap

THEOREM FlatMapRightIdentity ==
  ASSUME NEW A, NEW E, NEW Time, NEW r \in Results(A, E, Time)
  PROVE  FlatMap([s \in Successes(A, Time) |-> s], r) = r
  BY Shapes, SuccessShape, Tags DEF FlatMap, OnlySuccess

THEOREM FlatMapAssociative ==
  ASSUME NEW A, NEW B, NEW C, NEW E, NEW Time, NEW r \in Results(A, E, Time),
         NEW f \in [Successes(A, Time) -> Results(B, E, Time)],
         NEW g \in [Successes(B, Time) -> Results(C, E, Time)]
  PROVE  FlatMap(g, FlatMap(f, r)) = FlatMap([s \in Successes(A, Time) |-> FlatMap(g, f[s])], r)
<1> DEFINE h == [s \in Successes(A, Time) |-> FlatMap(g, f[s])]
<1>1. ASSUME NEW w \in BOOLEAN, r = Initial(w) PROVE FlatMap(g, FlatMap(f, r)) = FlatMap(h, r)
  BY <1>1, Tags DEF FlatMap
<1>2. ASSUME r \in Successes(A, Time) PROVE FlatMap(g, FlatMap(f, r)) = FlatMap(h, r)
  <2>1. FlatMap(f, r) = f[r] /\ FlatMap(h, r) = h[r]
    BY <1>2, FlatMapLeftIdentity
  <2> QED BY <1>2, <2>1
<1>3. ASSUME NEW e \in E, NEW w \in BOOLEAN, NEW p \in Successes(A, Time) \cup {None}, r = Failure(e, w, p)
      PROVE  FlatMap(g, FlatMap(f, r)) = FlatMap(h, r)
  <2>1. CASE p = None
    BY <1>3, <2>1, Tags DEF FlatMap
  <2>2. CASE p \in Successes(A, Time)
    <3>1. p # None
      BY <2>2, SuccessShape
    <3>2. FlatMap(f, r) = Failure(e, w, OnlySuccess(f[p]))
      BY <1>3, <3>1, Tags DEF FlatMap
    <3>3. FlatMap(h, r) = Failure(e, w, OnlySuccess(FlatMap(g, f[p])))
      BY <1>3, <3>1, <2>2, Tags DEF FlatMap
    <3>4. FlatMap(g, FlatMap(f, r)) =
            Failure(e, w, IF OnlySuccess(f[p]) = None THEN None ELSE OnlySuccess(g[OnlySuccess(f[p])]))
      BY <3>2, Tags DEF FlatMap
    <3>5. (IF OnlySuccess(f[p]) = None THEN None ELSE OnlySuccess(g[OnlySuccess(f[p])])) =
            OnlySuccess(FlatMap(g, f[p]))
      <4>1. f[p] \in Results(B, E, Time)
        BY <2>2
      <4>2. CASE f[p] \in Successes(B, Time)
        <5>1. FlatMap(g, f[p]) = g[f[p]]
          BY <4>2, FlatMapLeftIdentity
        <5>2. OnlySuccess(f[p]) = f[p] /\ f[p] # None
          BY <4>2, SuccessShape DEF OnlySuccess
        <5> QED BY <5>1, <5>2
      <4>3. CASE \E w2 \in BOOLEAN: f[p] = Initial(w2)
        BY <4>3, Tags DEF FlatMap, OnlySuccess
      <4>4. CASE \E e2 \in E, w2 \in BOOLEAN, p2 \in Successes(B, Time) \cup {None}: f[p] = Failure(e2, w2, p2)
        <5>1. f[p].tag = "Failure" /\ FlatMap(g, f[p]).tag = "Failure"
          BY <4>4, Tags DEF FlatMap
        <5> QED BY <5>1 DEF OnlySuccess
      <4> QED BY <4>1, <4>2, <4>3, <4>4, Shapes
    <3> QED BY <3>3, <3>4, <3>5
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, Shapes

(* A failure after any result shows what that result showed. *)
THEOREM PreviousIsKept ==
  ASSUME NEW A, NEW E, NEW Time, NEW r \in Results(A, E, Time), NEW e \in E, NEW w \in BOOLEAN
  PROVE  Last(FailureWithPrevious(e, w, r)) = Last(r)
<1>1. r # None
  BY Shapes, SuccessShape, Tags
<1> QED BY <1>1, Tags DEF Last, FailureWithPrevious

THEOREM MapKeepsLast ==
  ASSUME NEW A, NEW B, NEW E, NEW Time, NEW r \in Results(A, E, Time), NEW f \in [A -> B]
  PROVE  Last(Map(f, r)) = IF Last(r) = None THEN None ELSE MapSuccess(f, Last(r))
  BY Shapes, SuccessShape, Tags DEF Last, Map, MapSuccess

THEOREM WaitingIsIdempotent ==
  ASSUME NEW A, NEW E, NEW Time, NEW r \in Results(A, E, Time)
  PROVE  /\ Waiting(Waiting(r)) = Waiting(r)
         /\ Waiting(r).waiting = TRUE
         /\ Waiting(r).tag = r.tag
  BY DEF Waiting, Results, Initials, Successes, Failures
=============================================================================
