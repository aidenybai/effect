--------------------------- MODULE OptionsProofs ---------------------------
EXTENDS Options, TLAPS

LEMMA OptionCases ==
  ASSUME NEW A, NEW o \in Option(A)
  PROVE  (o = None /\ IsNone(o)) \/ (o = Some(o.value) /\ ~IsNone(o) /\ o.value \in A)
  BY DEF Option, None, Some, IsNone

LEMMA Tags ==
  /\ IsNone(None) /\ \A a : ~IsNone(Some(a)) /\ Some(a).value = a /\ None # Some(a)
  /\ \A a : ~IsFailure(Succeed(a)) /\ Succeed(a).success = a
  /\ \A e : IsFailure(Fail(e)) /\ Fail(e).failure = e
  BY DEF None, Some, IsNone, Succeed, Fail, IsFailure

LEMMA ResultCases ==
  ASSUME NEW A, NEW E, NEW r \in Result(A, E)
  PROVE  \/ r = Succeed(r.success) /\ ~IsFailure(r) /\ r.success \in A
         \/ r = Fail(r.failure) /\ IsFailure(r) /\ r.failure \in E
  BY DEF Result, Succeed, Fail, IsFailure

-----------------------------------------------------------------------------
(* Option is a functor, a monad and an alternative *)

THEOREM OptionFunctor ==
  ASSUME NEW A, NEW B, NEW C, NEW o \in Option(A), NEW f \in [A -> B], NEW g \in [B -> C]
  PROVE  /\ Map(o, f) \in Option(B)
         /\ Map(o, [a \in A |-> a]) = o
         /\ Map(Map(o, f), g) = Map(o, [a \in A |-> g[f[a]]])
  BY OptionCases, Tags DEF Map, Option

THEOREM OptionMonad ==
  ASSUME NEW A, NEW B, NEW C, NEW o \in Option(A), NEW a \in A,
         NEW f \in [A -> Option(B)], NEW g \in [B -> Option(C)]
  PROVE  /\ FlatMap(o, f) \in Option(B)
         /\ FlatMap(Some(a), f) = f[a]
         /\ FlatMap(o, [x \in A |-> Some(x)]) = o
         /\ FlatMap(FlatMap(o, f), g) = FlatMap(o, [x \in A |-> FlatMap(f[x], g)])
<1>1. FlatMap(o, f) \in Option(B)
  BY OptionCases, Tags DEF FlatMap, Option
<1> QED BY <1>1, OptionCases, Tags DEF FlatMap

THEOREM MapIsFlatMap ==
  ASSUME NEW A, NEW B, NEW o \in Option(A), NEW f \in [A -> B]
  PROVE  Map(o, f) = FlatMap(o, [a \in A |-> Some(f[a])])
  BY OptionCases, Tags DEF Map, FlatMap

THEOREM OptionAlternative ==
  ASSUME NEW A, NEW x \in Option(A), NEW y \in Option(A), NEW z \in Option(A)
  PROVE  /\ OrElse(OrElse(x, y), z) = OrElse(x, OrElse(y, z))
         /\ OrElse(None, x) = x /\ OrElse(x, None) = x
  BY OptionCases, Tags DEF OrElse

(* product is the applicative that flatMap gives, and it re-associates *)
THEOREM OptionApplicative ==
  ASSUME NEW A, NEW B, NEW C, NEW x \in Option(A), NEW y \in Option(B), NEW z \in Option(C)
  PROVE  /\ Product(x, y) = FlatMap(x, [a \in A |-> FlatMap(y, [b \in B |-> Some(<<a, b>>)])])
         /\ Map(Product(Product(x, y), z), [p \in (A \X B) \X C |-> <<p[1][1], <<p[1][2], p[2]>>>>])
              = Product(x, Product(y, z))
<1>1. CASE IsNone(x)
  BY <1>1, OptionCases, Tags DEF Product, FlatMap, Map
<1>2. CASE ~IsNone(x) /\ IsNone(y)
  BY <1>2, OptionCases, Tags DEF Product, FlatMap, Map
<1>3. CASE ~IsNone(x) /\ ~IsNone(y)
  <2>1. x = Some(x.value) /\ x.value \in A /\ y = Some(y.value) /\ y.value \in B
    BY <1>3, OptionCases
  <2>2. Product(x, y) = Some(<<x.value, y.value>>)
    BY <1>3 DEF Product
  <2>3. Product(x, y) = FlatMap(x, [a \in A |-> FlatMap(y, [b \in B |-> Some(<<a, b>>)])])
    BY <2>1, <2>2, Tags DEF FlatMap
  <2>4. CASE IsNone(z)
    BY <2>3, <2>4, Tags DEF Product, Map
  <2>5. CASE ~IsNone(z)
    <3>1. z = Some(z.value) /\ z.value \in C
      BY <2>5, OptionCases
    <3>2. Product(Product(x, y), z) = Some(<<<<x.value, y.value>>, z.value>>)
      BY <2>2, <2>5, Tags DEF Product
    <3>3. Product(x, Product(y, z)) = Some(<<x.value, <<y.value, z.value>>>>)
      BY <1>3, <2>5, Tags DEF Product
    <3>4. <<<<x.value, y.value>>, z.value>> \in (A \X B) \X C
      BY <2>1, <3>1
    <3> QED BY <2>3, <3>2, <3>3, <3>4, Tags DEF Map
  <2> QED BY <2>4, <2>5
<1> QED BY <1>1, <1>2, <1>3

(* filter keeps a value that satisfies both predicates, in any order *)
THEOREM FilterIsIntersection ==
  ASSUME NEW A, NEW o \in Option(A), NEW p \in [A -> BOOLEAN], NEW q \in [A -> BOOLEAN]
  PROVE  /\ Keep(Keep(o, p), q) = Keep(o, [a \in A |-> p[a] /\ q[a]])
         /\ Keep(Keep(o, p), p) = Keep(o, p)
         /\ Keep(o, p) = FlatMap(o, [a \in A |-> IF p[a] THEN Some(a) ELSE None])
  BY OptionCases, Tags DEF Keep, FlatMap

(* A combiner becomes a monoid with None as its identity, or keeps its own identity *)
THEOREM MergeIsMonoid ==
  ASSUME NEW A, NEW op(_, _), \A a, b \in A : op(a, b) \in A,
         \A a, b, c \in A : op(op(a, b), c) = op(a, op(b, c)),
         NEW x \in Option(A), NEW y \in Option(A), NEW z \in Option(A)
  PROVE  /\ Merge(Merge(x, y, op), z, op) = Merge(x, Merge(y, z, op), op)
         /\ Merge(None, x, op) = x /\ Merge(x, None, op) = x
         /\ Merge(x, y, op) \in Option(A)
<1>1. CASE IsNone(x) \/ IsNone(y) \/ IsNone(z)
  BY <1>1, OptionCases, Tags DEF Merge, Option
<1>2. CASE ~IsNone(x) /\ ~IsNone(y) /\ ~IsNone(z)
  BY <1>2, OptionCases, Tags DEF Merge, Option
<1> QED BY <1>1, <1>2

THEOREM MergeFailFastIsMonoid ==
  ASSUME NEW A, NEW op(_, _), NEW e \in A, \A a, b \in A : op(a, b) \in A,
         \A a, b, c \in A : op(op(a, b), c) = op(a, op(b, c)),
         \A a \in A : op(e, a) = a /\ op(a, e) = a,
         NEW x \in Option(A), NEW y \in Option(A), NEW z \in Option(A)
  PROVE  /\ MergeFailFast(MergeFailFast(x, y, op), z, op) = MergeFailFast(x, MergeFailFast(y, z, op), op)
         /\ MergeFailFast(Some(e), x, op) = x /\ MergeFailFast(x, Some(e), op) = x
         /\ MergeFailFast(None, x, op) = None /\ MergeFailFast(x, None, op) = None
<1>1. CASE IsNone(x) \/ IsNone(y) \/ IsNone(z)
  BY <1>1, OptionCases, Tags DEF MergeFailFast
<1>2. CASE ~IsNone(x) /\ ~IsNone(y) /\ ~IsNone(z)
  BY <1>2, OptionCases, Tags DEF MergeFailFast
<1> QED BY <1>1, <1>2

THEOREM OptionOrderIsOrder ==
  ASSUME NEW A, NEW O, O \in [A -> [A -> {-1, 0, 1}]],
         \A a \in A : O[a][a] = 0,
         \A a, b \in A : O[a][b] = -O[b][a],
         \A a, b, c \in A : O[a][b] <= 0 /\ O[b][c] <= 0 => O[a][c] <= 0,
         NEW x \in Option(A), NEW y \in Option(A), NEW z \in Option(A)
  PROVE  /\ OptionOrder(O, x, x) = 0
         /\ OptionOrder(O, x, y) = -OptionOrder(O, y, x)
         /\ OptionOrder(O, x, y) <= 0 /\ OptionOrder(O, y, z) <= 0 => OptionOrder(O, x, z) <= 0
<1>1. /\ \A u, v \in Option(A) : ~IsNone(u) /\ ~IsNone(v) => OptionOrder(O, u, v) = O[u.value][v.value]
      /\ \A u, v \in Option(A) : IsNone(u) /\ ~IsNone(v) => OptionOrder(O, u, v) = -1
      /\ \A u, v \in Option(A) : ~IsNone(u) /\ IsNone(v) => OptionOrder(O, u, v) = 1
      /\ \A u, v \in Option(A) : IsNone(u) /\ IsNone(v) => OptionOrder(O, u, v) = 0
  BY OptionCases, Tags DEF OptionOrder
<1>2. \A u \in Option(A) : ~IsNone(u) => u.value \in A
  BY OptionCases
<1>3. OptionOrder(O, x, x) = 0
  BY DEF OptionOrder
<1>4. OptionOrder(O, x, y) = -OptionOrder(O, y, x)
  BY <1>1, <1>2
<1>5. OptionOrder(O, x, y) <= 0 /\ OptionOrder(O, y, z) <= 0 => OptionOrder(O, x, z) <= 0
  <2>1. CASE IsNone(x)
    BY <1>1, <2>1
  <2>2. CASE ~IsNone(x)
    BY <1>1, <1>2, <2>2
  <2> QED BY <2>1, <2>2
<1> QED BY <1>3, <1>4, <1>5

-----------------------------------------------------------------------------
(* Result is a functor in both arguments and a monad *)

THEOREM ResultBifunctor ==
  ASSUME NEW A, NEW E, NEW r \in Result(A, E), NEW f \in [A -> A], NEW g \in [E -> E]
  PROVE  /\ MapBoth(r, f, g) = MapError(MapResult(r, f), g)
         /\ MapBoth(r, f, g) = MapResult(MapError(r, g), f)
         /\ MapResult(r, [a \in A |-> a]) = r
         /\ MapError(r, [e \in E |-> e]) = r
         /\ MapResult(MapResult(r, f), f) = MapResult(r, [a \in A |-> f[f[a]]])
         /\ MapBoth(r, f, g) \in Result(A, E)
<1>1. MapBoth(r, f, g) \in Result(A, E)
  BY ResultCases, Tags DEF MapBoth, Result
<1> QED BY <1>1, ResultCases, Tags DEF MapBoth, MapError, MapResult

THEOREM ResultMonad ==
  ASSUME NEW A, NEW B, NEW C, NEW E, NEW r \in Result(A, E), NEW a \in A,
         NEW f \in [A -> Result(B, E)], NEW g \in [B -> Result(C, E)]
  PROVE  /\ FlatMapResult(r, f) \in Result(B, E)
         /\ FlatMapResult(Succeed(a), f) = f[a]
         /\ FlatMapResult(r, [x \in A |-> Succeed(x)]) = r
         /\ FlatMapResult(FlatMapResult(r, f), g) = FlatMapResult(r, [x \in A |-> FlatMapResult(f[x], g)])
<1>1. FlatMapResult(r, f) \in Result(B, E)
  BY ResultCases, Tags DEF FlatMapResult, Result
<1> QED BY <1>1, ResultCases, Tags DEF FlatMapResult

(* flip swaps the two channels, so orElse is flatMap on the errors *)
THEOREM FlipSwaps ==
  ASSUME NEW A, NEW E, NEW r \in Result(A, E), NEW f \in [E -> Result(A, E)], NEW g \in [E -> E]
  PROVE  /\ Flip(Flip(r)) = r
         /\ Flip(MapError(r, g)) = MapResult(Flip(r), g)
         /\ Flip(OrElseResult(r, f)) = FlatMapResult(Flip(r), [e \in E |-> Flip(f[e])])
         /\ GetSuccess(Flip(r)) = GetFailure(r)
<1>1. CASE IsFailure(r)
  BY <1>1, ResultCases, Tags DEF Flip, MapError, MapResult, OrElseResult, FlatMapResult, GetSuccess, GetFailure
<1>2. CASE ~IsFailure(r)
  BY <1>2, ResultCases, Tags DEF Flip, MapError, MapResult, OrElseResult, FlatMapResult, GetSuccess, GetFailure
<1> QED BY <1>1, <1>2

THEOREM OptionRoundTrip ==
  ASSUME NEW A, NEW E, NEW o \in Option(A), NEW r \in Result(A, E), NEW e \in E
  PROVE  /\ GetSuccess(FromOption(o, e)) = o
         /\ IsFailure(r) => FromOption(GetSuccess(r), r.failure) = r
         /\ ~IsFailure(r) => FromOption(GetSuccess(r), e) = r
         /\ IsNone(GetSuccess(r)) <=> ~IsNone(GetFailure(r))
  BY OptionCases, ResultCases, Tags DEF GetSuccess, GetFailure, FromOption

-----------------------------------------------------------------------------
(* Filters form a category under compose, and `or` is associative *)

THEOREM FilterLaws ==
  ASSUME NEW A, NEW E, NEW p \in [A -> Result(A, E)], NEW q \in [A -> Result(A, E)],
         NEW s \in [A -> Result(A, E)], NEW i \in A
  PROVE  /\ Compose([a \in A |-> Compose(p, q, a)], s, i) = Compose(p, [a \in A |-> Compose(q, s, a)], i)
         /\ Compose([a \in A |-> Succeed(a)], p, i) = p[i]
         /\ Compose(p, [a \in A |-> Succeed(a)], i) = p[i]
         /\ Or([a \in A |-> Or(p, q, a)], s, i) = Or(p, [a \in A |-> Or(q, s, a)], i)
         /\ Compose(p, q, i) = FlatMapResult(p[i], q)
         /\ GetSuccess(ComposePassthrough(p, q, i)) = GetSuccess(Compose(p, q, i))
         /\ IsFailure(ComposePassthrough(p, q, i)) => ComposePassthrough(p, q, i) = Fail(i)
         /\ GetSuccess(Zip(p, q, i)) = Product(GetSuccess(p[i]), GetSuccess(q[i]))
<1>1. /\ p[i] \in Result(A, E) /\ q[i] \in Result(A, E) /\ s[i] \in Result(A, E)
      /\ \A a \in A : q[a] \in Result(A, E)
  OBVIOUS
<1>2. ~IsFailure(p[i]) => p[i].success \in A /\ q[p[i].success] \in Result(A, E) /\ p[i] = Succeed(p[i].success)
  BY <1>1, ResultCases
<1>3. IsFailure(p[i]) => p[i] = Fail(p[i].failure)
  BY <1>1, ResultCases
<1>4. /\ Compose([a \in A |-> Compose(p, q, a)], s, i) = Compose(p, [a \in A |-> Compose(q, s, a)], i)
      /\ Compose([a \in A |-> Succeed(a)], p, i) = p[i]
      /\ Compose(p, [a \in A |-> Succeed(a)], i) = p[i]
  BY <1>2, Tags DEF Compose
<1>5. Or([a \in A |-> Or(p, q, a)], s, i) = Or(p, [a \in A |-> Or(q, s, a)], i)
  BY DEF Or
<1>6. Compose(p, q, i) = FlatMapResult(p[i], q)
  BY <1>3 DEF Compose, FlatMapResult
<1>7. /\ GetSuccess(ComposePassthrough(p, q, i)) = GetSuccess(Compose(p, q, i))
      /\ IsFailure(ComposePassthrough(p, q, i)) => ComposePassthrough(p, q, i) = Fail(i)
  BY Tags DEF ComposePassthrough, Compose, GetSuccess
<1>8. GetSuccess(Zip(p, q, i)) = Product(GetSuccess(p[i]), GetSuccess(q[i]))
  BY Tags DEF Zip, Product, GetSuccess
<1> QED BY <1>4, <1>5, <1>6, <1>7, <1>8

-----------------------------------------------------------------------------

THEOREM AlwaysTyped == Spec => []TypeOK
<1>1. /\ \A a, b \in Value : Larger(a, b) \in Value
      /\ None \in Options /\ \A a \in Value : Some(a) \in Options
      /\ \A a \in Value : Succeed(a) \in Results /\ Fail(a) \in Results
  BY DEF Value, Larger, Options, Results, Option, Result
<1>2. /\ \A o \in Options : ~IsNone(o) => o.value \in Value
      /\ \A r \in Results : ~IsFailure(r) => r.success \in Value
      /\ \A r \in Results : IsFailure(r) => r.failure \in Value
  BY OptionCases, ResultCases DEF Options, Results
<1>3. Init => TypeOK
  BY <1>1 DEF Init, TypeOK
<1>4. ASSUME call' \in OptionCalls PROVE Answer(call') \in Options
  <2>1. CASE call'.op \in {"map", "flatMap", "filter"}
    BY <1>1, <1>2, <1>4, <2>1 DEF OptionCalls, Answer, Map, FlatMap, Keep
  <2>2. CASE call'.op \in {"orElse", "zipWith", "merge", "mergeFailFast"}
    <3>1. call'.self \in Options /\ call'.that \in Options
      BY <1>4, <2>2 DEF OptionCalls
    <3> QED BY <1>1, <1>2, <2>2, <3>1, Tags DEF Answer, OrElse, ZipWith, Product, Merge, MergeFailFast
  <2>3. CASE call'.op \in {"getSuccess", "getFailure"}
    BY <1>1, <1>2, <1>4, <2>3 DEF OptionCalls, Answer, GetSuccess, GetFailure
  <2> QED BY <1>4, <2>1, <2>2, <2>3 DEF OptionCalls
<1>5. ASSUME call' \in ResultCalls PROVE Answer(call') \in Results
  <2>1. CASE call'.op \in {"mapResult", "mapError", "mapBoth"}
    BY <1>1, <1>2, <1>5, <2>1 DEF ResultCalls, Answer, MapResult, MapError, MapBoth
  <2>2. CASE call'.op \in {"flatMapResult", "orElseResult"}
    BY <1>1, <1>2, <1>5, <2>2 DEF ResultCalls, Answer, FlatMapResult, OrElseResult
  <2>3. CASE call'.op \in {"flip", "fromOption"}
    BY <1>1, <1>2, <1>5, <2>3 DEF ResultCalls, Answer, Flip, FromOption
  <2>4. CASE call'.op \in {"or", "compose", "composePassthrough"}
    BY <1>1, <1>2, <1>5, <2>4 DEF ResultCalls, Answer, Or, Compose, ComposePassthrough
  <2> QED BY <1>5, <2>1, <2>2, <2>3, <2>4 DEF ResultCalls
<1>6. TypeOK /\ [Next]_<<call, answer>> => TypeOK'
  <2>1. Next => answer' \in Options \cup Results
    BY <1>4, <1>5 DEF Next
  <2>2. UNCHANGED <<call, answer>> => answer' = answer
    OBVIOUS
  <2> QED BY <2>1, <2>2 DEF TypeOK
<1> QED BY <1>3, <1>6, PTL DEF Spec
=============================================================================
