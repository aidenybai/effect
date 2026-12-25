------------------------------ MODULE Options ------------------------------
(***************************************************************************)
(* Option, UndefinedOr, Result and Filter.                                 *)
(***************************************************************************)
EXTENDS Integers, Sequences

(* The values are also the errors.  Combining two of them keeps the larger one. *)
CONSTANT Size

ASSUME SizeNat == Size \in Nat \ {0}

VARIABLES call, answer

Value == 1..Size

None == [tag |-> "None"]
Some(a) == [tag |-> "Some", value |-> a]
Option(A) == {None} \cup {Some(a) : a \in A}

Succeed(a) == [tag |-> "Success", success |-> a]
Fail(e) == [tag |-> "Failure", failure |-> e]
Result(A, E) == {Succeed(a) : a \in A} \cup {Fail(e) : e \in E}

IsNone(o) == o.tag = "None"
IsFailure(r) == r.tag = "Failure"

-----------------------------------------------------------------------------
(* Option.ts.  A function f of the source is a function of TLA+. *)

Map(o, f) == IF IsNone(o) THEN None ELSE Some(f[o.value])
FlatMap(o, f) == IF IsNone(o) THEN None ELSE f[o.value]
OrElse(o, that) == IF IsNone(o) THEN that ELSE o
Product(o, that) == IF ~IsNone(o) /\ ~IsNone(that) THEN Some(<<o.value, that.value>>) ELSE None
ZipWith(o, that, op(_, _)) ==
  LET pair == Product(o, that) IN IF IsNone(pair) THEN None ELSE Some(op(pair.value[1], pair.value[2]))
Keep(o, p) == IF IsNone(o) THEN None ELSE IF p[o.value] THEN Some(o.value) ELSE None

(* makeReducer keeps the only value, makeReducerFailFast needs both *)
Merge(o, that, op(_, _)) == IF IsNone(o) THEN that ELSE IF IsNone(that) THEN o ELSE Some(op(o.value, that.value))
MergeFailFast(o, that, op(_, _)) == IF IsNone(o) \/ IsNone(that) THEN None ELSE Some(op(o.value, that.value))

(* makeOrder puts None first.  O is the table of an order. *)
OptionOrder(O, x, y) ==
  IF x = y THEN 0
  ELSE IF ~IsNone(x) THEN (IF ~IsNone(y) THEN O[x.value][y.value] ELSE 1) ELSE -1

-----------------------------------------------------------------------------
(* Result.ts *)

MapResult(r, f) == IF IsFailure(r) THEN r ELSE Succeed(f[r.success])
MapError(r, f) == IF IsFailure(r) THEN Fail(f[r.failure]) ELSE r
MapBoth(r, f, g) == IF IsFailure(r) THEN Fail(g[r.failure]) ELSE Succeed(f[r.success])
FlatMapResult(r, f) == IF IsFailure(r) THEN Fail(r.failure) ELSE f[r.success]
OrElseResult(r, f) == IF IsFailure(r) THEN f[r.failure] ELSE Succeed(r.success)
Flip(r) == IF IsFailure(r) THEN Succeed(r.failure) ELSE Fail(r.success)

GetSuccess(r) == IF IsFailure(r) THEN None ELSE Some(r.success)
GetFailure(r) == IF IsFailure(r) THEN Some(r.failure) ELSE None
FromOption(o, e) == IF IsNone(o) THEN Fail(e) ELSE Succeed(o.value)

-----------------------------------------------------------------------------
(* Filter.ts: a filter is a function to results.  These run one on `input`. *)

Or(p, q, input) == IF IsFailure(p[input]) THEN q[input] ELSE p[input]
Compose(p, q, input) == IF IsFailure(p[input]) THEN p[input] ELSE q[p[input].success]
ComposePassthrough(p, q, input) ==
  IF IsFailure(p[input]) THEN Fail(input)
  ELSE IF IsFailure(q[p[input].success]) THEN Fail(input) ELSE q[p[input].success]
Zip(p, q, input) ==
  IF IsFailure(p[input]) THEN p[input]
  ELSE IF IsFailure(q[input]) THEN q[input] ELSE Succeed(<<p[input].success, q[input].success>>)

-----------------------------------------------------------------------------
(* One call after another.  Options.tla.ts makes the same calls to the source, *)
(* and its answers must be the ones of these definitions.                      *)

Larger(a, b) == IF a < b THEN b ELSE a
Options == Option(Value)
Results == Result(Value, Value)

(* TLC can't compare a boolean with a number, so fields of different types have different names *)
OptionCalls ==
  [op : {"map"}, self : Options, f : [Value -> Value]]
    \cup [op : {"flatMap"}, self : Options, k : [Value -> Options]]
    \cup [op : {"filter"}, self : Options, p : [Value -> BOOLEAN]]
    \cup [op : {"orElse", "zipWith", "merge", "mergeFailFast"}, self : Options, that : Options]
    \cup [op : {"getSuccess", "getFailure"}, self : Results]

ResultCalls ==
  [op : {"mapResult", "mapError"}, self : Results, f : [Value -> Value]]
    \cup [op : {"mapBoth"}, self : Results, f : [Value -> Value], g : [Value -> Value]]
    \cup [op : {"flatMapResult", "orElseResult"}, self : Results, k : [Value -> Results]]
    \cup [op : {"flip"}, self : Results]
    \cup [op : {"fromOption"}, self : Options, error : Value]
    \cup [op : {"or", "compose", "composePassthrough"}, input : Value, p : [Value -> Results], q : [Value -> Results]]

Answer(c) ==
  CASE c.op = "map" -> Map(c.self, c.f)
    [] c.op = "flatMap" -> FlatMap(c.self, c.k)
    [] c.op = "filter" -> Keep(c.self, c.p)
    [] c.op = "orElse" -> OrElse(c.self, c.that)
    [] c.op = "zipWith" -> ZipWith(c.self, c.that, Larger)
    [] c.op = "merge" -> Merge(c.self, c.that, Larger)
    [] c.op = "mergeFailFast" -> MergeFailFast(c.self, c.that, Larger)
    [] c.op = "getSuccess" -> GetSuccess(c.self)
    [] c.op = "getFailure" -> GetFailure(c.self)
    [] c.op = "mapResult" -> MapResult(c.self, c.f)
    [] c.op = "mapError" -> MapError(c.self, c.f)
    [] c.op = "mapBoth" -> MapBoth(c.self, c.f, c.g)
    [] c.op = "flatMapResult" -> FlatMapResult(c.self, c.k)
    [] c.op = "orElseResult" -> OrElseResult(c.self, c.k)
    [] c.op = "flip" -> Flip(c.self)
    [] c.op = "fromOption" -> FromOption(c.self, c.error)
    [] c.op = "or" -> Or(c.p, c.q, c.input)
    [] c.op = "compose" -> Compose(c.p, c.q, c.input)
    [] c.op = "composePassthrough" -> ComposePassthrough(c.p, c.q, c.input)

NoCall == [op |-> "none"]

Init == call = NoCall /\ answer = None
Next == call' \in OptionCalls \cup ResultCalls /\ answer' = Answer(call')
Spec == Init /\ [][Next]_<<call, answer>>

TypeOK == answer \in Options \cup Results
=============================================================================
