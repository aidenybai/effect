------------------------------- MODULE Orders -------------------------------
(***************************************************************************)
(* Order, Ordering, Equivalence, Combiner and Reducer.  An order is the    *)
(* table of its results.                                                   *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS S, Ranks

ASSUME RanksInt == Ranks \subseteq Int

VARIABLES call, answer

Ordering == {-1, 0, 1}
Sign(n) == IF n < 0 THEN -1 ELSE IF n = 0 THEN 0 ELSE 1

IsOrder(A, O) ==
  /\ O \in [A -> [A -> Ordering]]
  /\ \A x \in A : O[x][x] = 0
  /\ \A x, y \in A : O[x][y] = -O[y][x]
  /\ \A x, y, z \in A : O[x][y] <= 0 /\ O[y][z] <= 0 => O[x][z] <= 0

IsEquivalence(A, E) ==
  /\ E \in [A -> [A -> BOOLEAN]]
  /\ \A x \in A : E[x][x]
  /\ \A x, y \in A : E[x][y] => E[y][x]
  /\ \A x, y, z \in A : E[x][y] /\ E[y][z] => E[x][z]

-----------------------------------------------------------------------------
(* Order.ts: make returns 0 for identical values before it compares them *)

AlwaysEqual(A) == [x \in A |-> [y \in A |-> 0]]
Flip(A, O) == [x \in A |-> [y \in A |-> IF x = y THEN 0 ELSE O[y][x]]]
First(a, b) == IF a # 0 THEN a ELSE b
Combine(A, O, P) == [x \in A |-> [y \in A |-> IF x = y THEN 0 ELSE First(O[x][y], P[x][y])]]
MapInput(A, O, f) == [x \in A |-> [y \in A |-> IF x = y THEN 0 ELSE O[f[x]][f[y]]]]

Min(O, x, y) == IF x = y \/ O[x][y] < 1 THEN x ELSE y
Max(O, x, y) == IF x = y \/ O[x][y] > -1 THEN x ELSE y
Clamp(O, x, low, high) == Min(O, Max(O, x, low), high)
IsBetween(O, x, low, high) == O[x][low] # -1 /\ O[x][high] # 1

(* The loop of Order.Array ends at the first pair that differs *)
IsFirstDifference(O, a, b, i) ==
  /\ i \in 1..Len(a) /\ i <= Len(b) /\ O[a[i]][b[i]] # 0
  /\ \A j \in 1..(i - 1) : O[a[j]][b[j]] = 0

ArrayOrder(O, a, b) ==
  IF \E i \in 1..Len(a) : IsFirstDifference(O, a, b, i)
  THEN LET i == CHOOSE i \in 1..Len(a) : IsFirstDifference(O, a, b, i) IN O[a[i]][b[i]]
  ELSE Sign(Len(a) - Len(b))

-----------------------------------------------------------------------------
(* Equivalence.ts *)

AlwaysTrue(A) == [x \in A |-> [y \in A |-> TRUE]]
Both(A, E, F) == [x \in A |-> [y \in A |-> x = y \/ (E[x][y] /\ F[x][y])]]
MapEquivalence(A, E, f) == [x \in A |-> [y \in A |-> x = y \/ E[f[x]][f[y]]]]
FromOrder(A, O) == [x \in A |-> [y \in A |-> O[x][y] = 0]]
ArrayEquivalence(E, a, b) == Len(a) = Len(b) /\ \A i \in 1..Len(a) : E[a[i]][b[i]]

-----------------------------------------------------------------------------
(* Reducer.ts: `folds` holds the value of `out` after each element *)

IsMonoid(A, op(_, _), e) ==
  /\ e \in A
  /\ \A x, y \in A : op(x, y) \in A
  /\ \A x, y, z \in A : op(op(x, y), z) = op(x, op(y, z))
  /\ \A x \in A : op(e, x) = x /\ op(x, e) = x

IsFold(A, op(_, _), e, s, folds) ==
  /\ folds \in [0..Len(s) -> A]
  /\ folds[0] = e
  /\ \A i \in 1..Len(s) : folds[i] = op(folds[i - 1], s[i])

-----------------------------------------------------------------------------
(* One call after another.  Orders.tla.ts makes the same calls to the source, *)
(* and its answers must be the ones of these definitions.                     *)

(* Ranks reach every order and every equivalence of a finite S *)
Ranked(r) == [x \in S |-> [y \in S |-> Sign(r[x] - r[y])]]
SameRank(r) == [x \in S |-> [y \in S |-> r[x] = r[y]]]
Orders == {Ranked(r) : r \in [S -> Ranks]}
Equivalences == {SameRank(r) : r \in [S -> Ranks]}

OrderCalls ==
  [op : {"flip"}, self : Orders]
    \cup [op : {"combine"}, self : Orders, that : Orders]
    \cup [op : {"mapInput"}, self : Orders, f : [S -> S]]

EquivalenceCalls ==
  [op : {"both"}, self : Equivalences, that : Equivalences]
    \cup [op : {"mapEquivalence"}, self : Equivalences, f : [S -> S]]
    \cup [op : {"fromOrder"}, self : Orders]

Answer(c) ==
  CASE c.op = "flip" -> Flip(S, c.self)
    [] c.op = "combine" -> Combine(S, c.self, c.that)
    [] c.op = "mapInput" -> MapInput(S, c.self, c.f)
    [] c.op = "both" -> Both(S, c.self, c.that)
    [] c.op = "mapEquivalence" -> MapEquivalence(S, c.self, c.f)
    [] c.op = "fromOrder" -> FromOrder(S, c.self)

NoCall == [op |-> "none"]

Init == call = NoCall /\ answer = AlwaysEqual(S)
Next == call' \in OrderCalls \cup EquivalenceCalls /\ answer' = Answer(call')
Spec == Init /\ [][Next]_<<call, answer>>

IsLawful ==
  /\ call \in {NoCall} \cup OrderCalls => IsOrder(S, answer)
  /\ call \in EquivalenceCalls => IsEquivalence(S, answer)
=============================================================================
