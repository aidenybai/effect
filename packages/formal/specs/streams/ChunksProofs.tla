----------------------------- MODULE ChunksProofs -----------------------------
EXTENDS FoldProofs, NaturalsInduction, SequenceTheorems, TLAPS

(***************************************************************************)
(* Folds by induction from the left: over nothing, and over one element    *)
(* more.                                                                   *)
(***************************************************************************)
LEMMA FoldEmpty ==
  ASSUME NEW f, NEW s
  PROVE  Fold(f, s, <<>>) = s
BY FoldRun, RunDef

LEMMA FoldAppend ==
  ASSUME NEW f, NEW s, NEW E, NEW xs \in Seq(E), NEW e \in E
  PROVE  Fold(f, s, Append(xs, e)) = f[<<Fold(f, s, xs), e>>]
<1> DEFINE ys == Append(xs, e)
           P(n) == n <= Len(xs) => Run(f, s, ys)[n] = Run(f, s, xs)[n]
<1>0. /\ Len(xs) \in Nat
      /\ Len(ys) = Len(xs) + 1
      /\ ys[Len(xs) + 1] = e
      /\ \A i \in 1..Len(xs) : ys[i] = xs[i]
  OBVIOUS
<1> HIDE DEF ys
<1>1. P(0)
  BY RunDef
<1>2. \A n \in Nat : P(n) => P(n + 1)
  <2> SUFFICES ASSUME NEW n \in Nat, P(n), n + 1 <= Len(xs)
               PROVE  Run(f, s, ys)[n + 1] = Run(f, s, xs)[n + 1]
    OBVIOUS
  <2>1. \A zs : Run(f, s, zs)[n + 1] = f[<<Run(f, s, zs)[n], zs[n + 1]>>]
    <3> TAKE zs
    <3>1. n + 1 \in Nat /\ n + 1 /= 0 /\ (n + 1) - 1 = n
      OBVIOUS
    <3> QED BY <3>1, RunDef
  <2>2. ys[n + 1] = xs[n + 1]
    BY <1>0
  <2> QED BY <2>1, <2>2
<1>3. \A n \in Nat : P(n)
  <2> HIDE DEF P
  <2> QED BY <1>1, <1>2, NatInduction, Isa
<1>4. Run(f, s, ys)[Len(xs)] = Run(f, s, xs)[Len(xs)]
  BY <1>0, <1>3
<1>5. Run(f, s, ys)[Len(xs) + 1] = f[<<Run(f, s, ys)[Len(xs)], ys[Len(xs) + 1]>>]
  <2>1. Len(xs) + 1 \in Nat /\ Len(xs) + 1 /= 0 /\ (Len(xs) + 1) - 1 = Len(xs)
    BY <1>0
  <2> QED BY <2>1, RunDef
<1> QED BY <1>0, <1>4, <1>5, FoldRun DEF ys

LEMMA FoldType ==
  ASSUME NEW S, NEW E, NEW f \in [S \X E -> S], NEW s \in S, NEW xs \in Seq(E)
  PROVE  Fold(f, s, xs) \in S
<1> DEFINE P(ys) == Fold(f, s, ys) \in S
<1>1. P(<<>>)
  BY FoldEmpty
<1>2. \A ys \in Seq(E), e \in E : P(ys) => P(Append(ys, e))
  BY FoldAppend
<1> HIDE DEF P
<1>3. \A ys \in Seq(E) : P(ys)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

THEOREM FoldConcat ==
  ASSUME NEW f, NEW s, NEW E, NEW xs \in Seq(E), NEW ys \in Seq(E)
  PROVE  Fold(f, s, xs \o ys) = Fold(f, Fold(f, s, xs), ys)
<1> DEFINE P(zs) == Fold(f, s, xs \o zs) = Fold(f, Fold(f, s, xs), zs)
<1>1. P(<<>>)
  BY FoldEmpty, ConcatEmptySeq
<1>2. ASSUME NEW zs \in Seq(E), NEW e \in E, P(zs) PROVE P(Append(zs, e))
  <2>1. xs \o Append(zs, e) = Append(xs \o zs, e) /\ xs \o zs \in Seq(E)
    OBVIOUS
  <2> QED BY <1>2, <2>1, FoldAppend
<1> HIDE DEF P
<1>3. \A zs \in Seq(E) : P(zs)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

(***************************************************************************)
(* The result of an operator never depends on the chunks: a fold chunk by  *)
(* chunk is the fold over the elements.                                    *)
(***************************************************************************)
LEMMA FlatType ==
  ASSUME NEW E, NEW cs \in Seq(Seq(E))
  PROVE  Flat(E, cs) \in Seq(E)
<1>1. Concat(E) \in [Seq(E) \X Seq(E) -> Seq(E)]
  BY DEF Concat
<1>2. <<>> \in Seq(E)
  OBVIOUS
<1> QED BY <1>1, <1>2, FoldType DEF Flat

LEMMA FlatAppend ==
  ASSUME NEW E, NEW cs \in Seq(Seq(E)), NEW c \in Seq(E)
  PROVE  Flat(E, Append(cs, c)) = Flat(E, cs) \o c
<1>1. Flat(E, Append(cs, c)) = Concat(E)[<<Flat(E, cs), c>>]
  BY FoldAppend DEF Flat
<1> QED BY <1>1, FlatType DEF Concat

THEOREM ChunksDontMatter ==
  ASSUME NEW S, NEW E, NEW f \in [S \X E -> S], NEW s \in S, NEW cs \in Seq(Seq(E))
  PROVE  FoldChunks(f, S, E, s, cs) = Fold(f, s, Flat(E, cs))
<1> DEFINE P(ds) == FoldChunks(f, S, E, s, ds) = Fold(f, s, Flat(E, ds))
<1>1. P(<<>>)
  BY FoldEmpty DEF FoldChunks, Flat
<1>2. ASSUME NEW ds \in Seq(Seq(E)), NEW c \in Seq(E), P(ds) PROVE P(Append(ds, c))
  <2>1. FoldChunks(f, S, E, s, Append(ds, c)) = Chunkwise(f, S, E)[<<FoldChunks(f, S, E, s, ds), c>>]
    BY FoldAppend DEF FoldChunks
  <2>2. Flat(E, ds) \in Seq(E) /\ Fold(f, s, Flat(E, ds)) \in S
    BY FlatType, FoldType
  <2>3. FoldChunks(f, S, E, s, Append(ds, c)) = Fold(f, Fold(f, s, Flat(E, ds)), c)
    BY <1>2, <2>1, <2>2 DEF Chunkwise
  <2>4. Fold(f, s, Flat(E, ds) \o c) = Fold(f, Fold(f, s, Flat(E, ds)), c)
    BY <2>2, FoldConcat
  <2> QED BY <2>3, <2>4, FlatAppend
<1> HIDE DEF P
<1>3. \A ds \in Seq(Seq(E)) : P(ds)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

COROLLARY SameElementsSameResult ==
  ASSUME NEW S, NEW E, NEW f \in [S \X E -> S], NEW s \in S,
         NEW cs \in Seq(Seq(E)), NEW ds \in Seq(Seq(E)),
         Flat(E, cs) = Flat(E, ds)
  PROVE  FoldChunks(f, S, E, s, cs) = FoldChunks(f, S, E, s, ds)
BY ChunksDontMatter

(***************************************************************************)
(* What the operators compute.                                             *)
(***************************************************************************)
LEMMA SubSeqAppend ==
  ASSUME NEW E, NEW xs \in Seq(E), NEW e \in E, NEW m \in 1..(Len(xs) + 1)
  PROVE  /\ \A n \in 0..Len(xs) : SubSeq(Append(xs, e), m, n) = SubSeq(xs, m, n)
         /\ SubSeq(Append(xs, e), m, Len(xs) + 1) = Append(SubSeq(xs, m, Len(xs)), e)
  OBVIOUS

THEOREM MapFold ==
  ASSUME NEW E, NEW A, NEW g \in [E -> A], NEW xs \in Seq(E)
  PROVE  Fold(Map(g, E, A), Start(0), xs) =
           [st |-> 0, out |-> [i \in 1..Len(xs) |-> g[xs[i]]]]
<1> DEFINE Res(ys) == [i \in 1..Len(ys) |-> g[ys[i]]]
           P(ys) == Fold(Map(g, E, A), Start(0), ys) = [st |-> 0, out |-> Res(ys)]
<1>1. P(<<>>)
  <2>1. Res(<<>>) = <<>>
    OBVIOUS
  <2> QED BY <2>1, FoldEmpty DEF Start
<1>2. ASSUME NEW ys \in Seq(E), NEW e \in E, P(ys) PROVE P(Append(ys, e))
  <2>1. Res(ys) \in Seq(A) /\ Append(Res(ys), g[e]) = Res(Append(ys, e))
    OBVIOUS
  <2> HIDE DEF Res
  <2>2. [st |-> 0, out |-> Res(ys)] \in States({0}, A)
    BY <2>1 DEF States
  <2>3. Fold(Map(g, E, A), Start(0), Append(ys, e)) = Map(g, E, A)[<<[st |-> 0, out |-> Res(ys)], e>>]
    BY <1>2, FoldAppend
  <2> QED BY <2>1, <2>2, <2>3 DEF Map
<1> HIDE DEF P
<1>3. \A ys \in Seq(E) : P(ys)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

THEOREM TakeFold ==
  ASSUME NEW E, NEW n \in Nat, NEW xs \in Seq(E)
  PROVE  Fold(Take(n, E), Start(0), xs) =
           [st |-> Min(n, Len(xs)), out |-> SubSeq(xs, 1, Min(n, Len(xs)))]
<1> DEFINE Res(ys) == [st |-> Min(n, Len(ys)), out |-> SubSeq(ys, 1, Min(n, Len(ys)))]
           P(ys) == Fold(Take(n, E), Start(0), ys) = Res(ys)
<1>1. P(<<>>)
  <2>1. Res(<<>>) = Start(0)
    BY DEF Start, Min
  <2> QED BY <2>1, FoldEmpty
<1>2. ASSUME NEW ys \in Seq(E), NEW e \in E, P(ys) PROVE P(Append(ys, e))
  <2>1. Res(ys) \in States(Nat, E)
    BY DEF States, Min
  <2>2. Fold(Take(n, E), Start(0), Append(ys, e)) = Take(n, E)[<<Res(ys), e>>]
    BY <1>2, FoldAppend
  <2>3. Take(n, E)[<<Res(ys), e>>] =
          IF Res(ys).st >= n THEN Res(ys)
          ELSE [st |-> Res(ys).st + 1, out |-> Append(Res(ys).out, e)]
    BY <2>1 DEF Take
  <2>4. Len(ys) \in Nat /\ Len(Append(ys, e)) = Len(ys) + 1
    OBVIOUS
  <2>5. CASE Len(ys) >= n
    <3>1. Min(n, Len(ys)) = n /\ Min(n, Len(ys) + 1) = n
      BY <2>4, <2>5 DEF Min
    <3>2. SubSeq(Append(ys, e), 1, n) = SubSeq(ys, 1, n)
      BY <2>4, <2>5, SubSeqAppend
    <3> QED BY <2>2, <2>3, <2>4, <3>1, <3>2
  <2>6. CASE Len(ys) < n
    <3>1. Min(n, Len(ys)) = Len(ys) /\ Min(n, Len(ys) + 1) = Len(ys) + 1
      BY <2>4, <2>6 DEF Min
    <3>2. SubSeq(Append(ys, e), 1, Len(ys) + 1) = Append(SubSeq(ys, 1, Len(ys)), e)
      BY <2>4, SubSeqAppend
    <3> QED BY <2>2, <2>3, <2>4, <2>6, <3>1, <3>2
  <2> QED BY <2>4, <2>5, <2>6
<1> HIDE DEF P
<1>3. \A ys \in Seq(E) : P(ys)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

THEOREM DropFold ==
  ASSUME NEW E, NEW n \in Nat, NEW xs \in Seq(E)
  PROVE  Fold(Drop(n, E), Start(0), xs) =
           [st |-> Min(n, Len(xs)), out |-> SubSeq(xs, n + 1, Len(xs))]
<1> DEFINE Res(ys) == [st |-> Min(n, Len(ys)), out |-> SubSeq(ys, n + 1, Len(ys))]
           P(ys) == Fold(Drop(n, E), Start(0), ys) = Res(ys)
<1>1. P(<<>>)
  <2>1. Res(<<>>) = Start(0)
    BY DEF Start, Min
  <2> QED BY <2>1, FoldEmpty
<1>2. ASSUME NEW ys \in Seq(E), NEW e \in E, P(ys) PROVE P(Append(ys, e))
  <2>1. Res(ys) \in States(Nat, E)
    BY DEF States, Min
  <2>2. Fold(Drop(n, E), Start(0), Append(ys, e)) = Drop(n, E)[<<Res(ys), e>>]
    BY <1>2, FoldAppend
  <2>3. Drop(n, E)[<<Res(ys), e>>] =
          IF Res(ys).st < n THEN [st |-> Res(ys).st + 1, out |-> Res(ys).out]
          ELSE [st |-> Res(ys).st, out |-> Append(Res(ys).out, e)]
    BY <2>1 DEF Drop, States
  <2>4. Len(ys) \in Nat /\ Len(Append(ys, e)) = Len(ys) + 1
    OBVIOUS
  <2>5. CASE Len(ys) >= n
    <3>1. Min(n, Len(ys)) = n /\ Min(n, Len(ys) + 1) = n
      BY <2>4, <2>5 DEF Min
    <3>2. SubSeq(Append(ys, e), n + 1, Len(ys) + 1) = Append(SubSeq(ys, n + 1, Len(ys)), e)
      BY <2>4, <2>5, SubSeqAppend
    <3> QED BY <2>2, <2>3, <2>4, <3>1, <3>2
  <2>6. CASE Len(ys) < n
    <3>1. Min(n, Len(ys)) = Len(ys) /\ Min(n, Len(ys) + 1) = Len(ys) + 1
      BY <2>4, <2>6 DEF Min
    <3>2. SubSeq(Append(ys, e), n + 1, Len(ys) + 1) = <<>> /\ SubSeq(ys, n + 1, Len(ys)) = <<>>
      BY <2>4, <2>6, SubSeqEmpty
    <3> QED BY <2>2, <2>3, <2>4, <2>6, <3>1, <3>2
  <2> QED BY <2>4, <2>5, <2>6
<1> HIDE DEF P
<1>3. \A ys \in Seq(E) : P(ys)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

(* Together, take and drop split the input: nothing is lost or repeated.   *)
COROLLARY TakeThenDrop ==
  ASSUME NEW E, NEW n \in Nat, NEW xs \in Seq(E)
  PROVE  Fold(Take(n, E), Start(0), xs).out \o Fold(Drop(n, E), Start(0), xs).out = xs
<1>1. Len(xs) \in Nat
  OBVIOUS
<1>2. CASE n <= Len(xs)
  BY <1>1, <1>2, TakeFold, DropFold DEF Min
<1>3. CASE n > Len(xs)
  <2>1. SubSeq(xs, 1, Len(xs)) = xs /\ SubSeq(xs, n + 1, Len(xs)) = <<>>
    BY <1>1, <1>3, SubSeqEmpty
  <2> QED BY <1>1, <1>3, <2>1, TakeFold, DropFold DEF Min
<1> QED BY <1>1, <1>2, <1>3

(* take stops in front of the first element that fails, and drop at it.    *)
THEOREM TakeWhileFold ==
  ASSUME NEW E, NEW p \in [E -> BOOLEAN], NEW xs \in Seq(E)
  PROVE  \E k \in 0..Len(xs) :
           LET end == Fold(TakeWhile(p, E), Start(TRUE), xs)
           IN  /\ end = [st |-> k = Len(xs), out |-> SubSeq(xs, 1, k)]
               /\ \A i \in 1..k : p[xs[i]]
               /\ k < Len(xs) => ~p[xs[k + 1]]
<1> DEFINE Res(ys, k) == [st |-> k = Len(ys), out |-> SubSeq(ys, 1, k)]
           P(ys) == \E k \in 0..Len(ys) :
             /\ Fold(TakeWhile(p, E), Start(TRUE), ys) = Res(ys, k)
             /\ \A i \in 1..k : p[ys[i]]
             /\ k < Len(ys) => ~p[ys[k + 1]]
<1>1. P(<<>>)
  <2>1. Res(<<>>, 0) = Start(TRUE) /\ Len(<<>>) = 0
    BY DEF Start
  <2> QED BY <2>1, FoldEmpty
<1>2. ASSUME NEW ys \in Seq(E), NEW e \in E, P(ys) PROVE P(Append(ys, e))
  <2>1. PICK k \in 0..Len(ys) :
          /\ Fold(TakeWhile(p, E), Start(TRUE), ys) = Res(ys, k)
          /\ \A i \in 1..k : p[ys[i]]
          /\ k < Len(ys) => ~p[ys[k + 1]]
    BY <1>2
  <2>2. Res(ys, k) \in States(BOOLEAN, E)
    BY DEF States
  <2>3. /\ Len(ys) \in Nat /\ Len(Append(ys, e)) = Len(ys) + 1
        /\ \A i \in 1..Len(ys) : Append(ys, e)[i] = ys[i]
        /\ Append(ys, e)[Len(ys) + 1] = e
    OBVIOUS
  <2>4. Fold(TakeWhile(p, E), Start(TRUE), Append(ys, e)) =
          IF k = Len(ys) /\ p[e] THEN [st |-> TRUE, out |-> Append(SubSeq(ys, 1, k), e)]
          ELSE [st |-> FALSE, out |-> SubSeq(ys, 1, k)]
    <3>1. Fold(TakeWhile(p, E), Start(TRUE), Append(ys, e)) = TakeWhile(p, E)[<<Res(ys, k), e>>]
      BY <2>1, FoldAppend
    <3> QED BY <2>2, <3>1 DEF TakeWhile, States
  <2>5. CASE k = Len(ys) /\ p[e]
    <3>1. SubSeq(Append(ys, e), 1, k + 1) = Append(SubSeq(ys, 1, k), e)
      BY <2>3, <2>5, SubSeqAppend
    <3>2. Fold(TakeWhile(p, E), Start(TRUE), Append(ys, e)) = Res(Append(ys, e), k + 1)
      BY <2>3, <2>4, <2>5, <3>1
    <3> HIDE DEF Res
    <3> QED BY <2>1, <2>3, <2>5, <3>2
  <2>6. CASE ~(k = Len(ys) /\ p[e])
    <3>1. SubSeq(Append(ys, e), 1, k) = SubSeq(ys, 1, k)
      BY <2>3, SubSeqAppend
    <3>2. Fold(TakeWhile(p, E), Start(TRUE), Append(ys, e)) = Res(Append(ys, e), k)
      BY <2>3, <2>4, <2>6, <3>1
    <3> HIDE DEF Res
    <3> QED BY <2>1, <2>3, <2>6, <3>2
  <2> QED BY <2>5, <2>6
<1> HIDE DEF P
<1>3. \A ys \in Seq(E) : P(ys)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

THEOREM DropWhileFold ==
  ASSUME NEW E, NEW p \in [E -> BOOLEAN], NEW xs \in Seq(E)
  PROVE  \E k \in 0..Len(xs) :
           LET end == Fold(DropWhile(p, E), Start(TRUE), xs)
           IN  /\ end = [st |-> k = Len(xs), out |-> SubSeq(xs, k + 1, Len(xs))]
               /\ \A i \in 1..k : p[xs[i]]
               /\ k < Len(xs) => ~p[xs[k + 1]]
<1> DEFINE Res(ys, k) == [st |-> k = Len(ys), out |-> SubSeq(ys, k + 1, Len(ys))]
           P(ys) == \E k \in 0..Len(ys) :
             /\ Fold(DropWhile(p, E), Start(TRUE), ys) = Res(ys, k)
             /\ \A i \in 1..k : p[ys[i]]
             /\ k < Len(ys) => ~p[ys[k + 1]]
<1>1. P(<<>>)
  <2>1. Res(<<>>, 0) = Start(TRUE) /\ Len(<<>>) = 0
    BY DEF Start
  <2> QED BY <2>1, FoldEmpty
<1>2. ASSUME NEW ys \in Seq(E), NEW e \in E, P(ys) PROVE P(Append(ys, e))
  <2>1. PICK k \in 0..Len(ys) :
          /\ Fold(DropWhile(p, E), Start(TRUE), ys) = Res(ys, k)
          /\ \A i \in 1..k : p[ys[i]]
          /\ k < Len(ys) => ~p[ys[k + 1]]
    BY <1>2
  <2>2. Res(ys, k) \in States(BOOLEAN, E)
    BY DEF States
  <2>3. /\ Len(ys) \in Nat /\ Len(Append(ys, e)) = Len(ys) + 1
        /\ \A i \in 1..Len(ys) : Append(ys, e)[i] = ys[i]
        /\ Append(ys, e)[Len(ys) + 1] = e
    OBVIOUS
  <2>4. Fold(DropWhile(p, E), Start(TRUE), Append(ys, e)) =
          IF k = Len(ys) /\ p[e] THEN Res(ys, k)
          ELSE [st |-> FALSE, out |-> Append(SubSeq(ys, k + 1, Len(ys)), e)]
    <3>1. Fold(DropWhile(p, E), Start(TRUE), Append(ys, e)) = DropWhile(p, E)[<<Res(ys, k), e>>]
      BY <2>1, FoldAppend
    <3> QED BY <2>2, <3>1 DEF DropWhile, States
  <2>5. CASE k = Len(ys) /\ p[e]
    <3>1. SubSeq(Append(ys, e), k + 2, k + 1) = <<>> /\ SubSeq(ys, k + 1, k) = <<>>
      BY SubSeqEmpty
    <3>2. Fold(DropWhile(p, E), Start(TRUE), Append(ys, e)) = Res(Append(ys, e), k + 1)
      BY <2>3, <2>4, <2>5, <3>1
    <3> HIDE DEF Res
    <3> QED BY <2>1, <2>3, <2>5, <3>2
  <2>6. CASE ~(k = Len(ys) /\ p[e])
    <3>1. SubSeq(Append(ys, e), k + 1, Len(ys) + 1) = Append(SubSeq(ys, k + 1, Len(ys)), e)
      BY <2>3, SubSeqAppend
    <3>2. Fold(DropWhile(p, E), Start(TRUE), Append(ys, e)) = Res(Append(ys, e), k)
      BY <2>3, <2>4, <2>6, <3>1
    <3> HIDE DEF Res
    <3> QED BY <2>1, <2>3, <2>6, <3>2
  <2> QED BY <2>5, <2>6
<1> HIDE DEF P
<1>3. \A ys \in Seq(E) : P(ys)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

(* The groups are the input cut behind every n elements.                   *)
THEOREM GroupedFold ==
  ASSUME NEW E, NEW n \in Nat \ {0}, NEW xs \in Seq(E)
  PROVE  LET end == Fold(Grouped(n, E), Start(<<>>), xs)
         IN  /\ end \in States(Seq(E), Seq(E))
             /\ Flat(E, end.out) \o end.st = xs
             /\ \A i \in 1..Len(end.out) : Len(end.out[i]) = n
             /\ Len(end.st) < n
<1> DEFINE End(ys) == Fold(Grouped(n, E), Start(<<>>), ys)
           P(ys) == /\ End(ys) \in States(Seq(E), Seq(E))
                    /\ Flat(E, End(ys).out) \o End(ys).st = ys
                    /\ \A i \in 1..Len(End(ys).out) : Len(End(ys).out[i]) = n
                    /\ Len(End(ys).st) < n
<1>1. P(<<>>)
  <2>1. End(<<>>) = [st |-> <<>>, out |-> <<>>]
    BY FoldEmpty DEF Start
  <2>2. Flat(E, <<>>) = <<>>
    BY FoldEmpty DEF Flat
  <2> HIDE DEF End
  <2> QED BY <2>1, <2>2 DEF States
<1>2. ASSUME NEW ys \in Seq(E), NEW e \in E, P(ys) PROVE P(Append(ys, e))
  <2>1. PICK st \in Seq(E), out \in Seq(Seq(E)) : End(ys) = [st |-> st, out |-> out]
    BY <1>2 DEF States
  <2>2. End(Append(ys, e)) =
          IF Len(st) + 1 < n THEN [st |-> Append(st, e), out |-> out]
          ELSE [st |-> <<>>, out |-> Append(out, Append(st, e))]
    <3>1. End(Append(ys, e)) = Grouped(n, E)[<<[st |-> st, out |-> out], e>>]
      BY <2>1, FoldAppend
    <3> QED BY <3>1 DEF Grouped, States
  <2>3. /\ Flat(E, out) \in Seq(E)
        /\ Flat(E, out) \o st = ys
        /\ \A i \in 1..Len(out) : Len(out[i]) = n
        /\ Len(st) < n
    BY <1>2, <2>1, FlatType
  <2> HIDE DEF End
  <2>4. Flat(E, out) \o Append(st, e) = Append(ys, e)
    BY <2>3
  <2>5. CASE Len(st) + 1 < n
    BY <2>2, <2>3, <2>4, <2>5 DEF States
  <2>6. CASE ~(Len(st) + 1 < n)
    <3>1. Len(Append(st, e)) = n /\ Append(st, e) \in Seq(E)
      BY <2>3, <2>6
    <3>2. Flat(E, Append(out, Append(st, e))) = Append(ys, e)
      BY <2>4, <3>1, FlatAppend
    <3>3. Append(ys, e) \o <<>> = Append(ys, e)
      OBVIOUS
    <3>4. \A i \in 1..Len(Append(out, Append(st, e))) : Len(Append(out, Append(st, e))[i]) = n
      BY <2>3, <3>1
    <3> QED BY <2>2, <2>6, <3>1, <3>2, <3>3, <3>4 DEF States
  <2> QED BY <2>5, <2>6
<1> HIDE DEF P
<1>3. \A ys \in Seq(E) : P(ys)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

(***************************************************************************)
(* The monad laws.                                                         *)
(***************************************************************************)
LEMMA BindFold ==
  ASSUME NEW E, NEW A, NEW g \in [E -> Seq(A)], NEW xs \in Seq(E)
  PROVE  /\ Bind(g, E, A, xs) \in Seq(A)
         /\ Fold(FlatMap(g, E, A), Start(0), xs) = [st |-> 0, out |-> Bind(g, E, A, xs)]
<1>1. FlatMap(g, E, A) \in [States({0}, A) \X E -> States({0}, A)]
  BY DEF FlatMap, States
<1>2. Start(0) \in States({0}, A)
  BY DEF Start, States
<1>3. Fold(FlatMap(g, E, A), Start(0), xs) \in States({0}, A)
  BY <1>1, <1>2, FoldType
<1> QED BY <1>3 DEF Bind, States

LEMMA BindEmpty ==
  ASSUME NEW E, NEW A, NEW g
  PROVE  Bind(g, E, A, <<>>) = <<>>
BY FoldEmpty DEF Bind, Start

LEMMA BindAppend ==
  ASSUME NEW E, NEW A, NEW g \in [E -> Seq(A)], NEW xs \in Seq(E), NEW e \in E
  PROVE  Bind(g, E, A, Append(xs, e)) = Bind(g, E, A, xs) \o g[e]
<1>1. Fold(FlatMap(g, E, A), Start(0), Append(xs, e)) =
        FlatMap(g, E, A)[<<[st |-> 0, out |-> Bind(g, E, A, xs)], e>>]
  BY BindFold, FoldAppend
<1>2. [st |-> 0, out |-> Bind(g, E, A, xs)] \in States({0}, A)
  BY BindFold DEF States
<1>3. Fold(FlatMap(g, E, A), Start(0), Append(xs, e)).out = Bind(g, E, A, xs) \o g[e]
  BY <1>1, <1>2 DEF FlatMap, States
<1> QED BY <1>3 DEF Bind

LEMMA BindConcat ==
  ASSUME NEW E, NEW A, NEW g \in [E -> Seq(A)], NEW xs \in Seq(E), NEW ys \in Seq(E)
  PROVE  Bind(g, E, A, xs \o ys) = Bind(g, E, A, xs) \o Bind(g, E, A, ys)
<1> DEFINE P(zs) == Bind(g, E, A, xs \o zs) = Bind(g, E, A, xs) \o Bind(g, E, A, zs)
<1>1. P(<<>>)
  BY BindEmpty, BindFold, ConcatEmptySeq
<1>2. ASSUME NEW zs \in Seq(E), NEW e \in E, P(zs) PROVE P(Append(zs, e))
  <2>1. xs \o Append(zs, e) = Append(xs \o zs, e) /\ xs \o zs \in Seq(E)
    OBVIOUS
  <2>2. Bind(g, E, A, xs \o Append(zs, e)) = (Bind(g, E, A, xs) \o Bind(g, E, A, zs)) \o g[e]
    BY <1>2, <2>1, BindAppend
  <2>3. Bind(g, E, A, xs) \in Seq(A) /\ Bind(g, E, A, zs) \in Seq(A) /\ g[e] \in Seq(A)
    BY BindFold
  <2>4. (Bind(g, E, A, xs) \o Bind(g, E, A, zs)) \o g[e] = Bind(g, E, A, xs) \o (Bind(g, E, A, zs) \o g[e])
    BY <2>3, ConcatAssociative
  <2> QED BY <2>2, <2>4, BindAppend
<1> HIDE DEF P
<1>3. \A zs \in Seq(E) : P(zs)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P

THEOREM LeftIdentity ==
  ASSUME NEW E, NEW A, NEW g \in [E -> Seq(A)], NEW e \in E
  PROVE  Bind(g, E, A, <<e>>) = g[e]
<1>1. <<e>> = Append(<<>>, e) /\ <<>> \in Seq(E)
  OBVIOUS
<1>2. Bind(g, E, A, <<e>>) = <<>> \o g[e]
  BY <1>1, BindAppend, BindEmpty
<1> QED BY <1>2, ConcatEmptySeq

THEOREM RightIdentity ==
  ASSUME NEW E, NEW xs \in Seq(E)
  PROVE  Bind([e \in E |-> <<e>>], E, E, xs) = xs
<1> DEFINE unit == [e \in E |-> <<e>>]
           P(zs) == Bind(unit, E, E, zs) = zs
<1>0. unit \in [E -> Seq(E)] /\ \A e \in E : unit[e] = <<e>>
  OBVIOUS
<1> HIDE DEF unit
<1>1. P(<<>>)
  BY BindEmpty
<1>2. ASSUME NEW zs \in Seq(E), NEW e \in E, P(zs) PROVE P(Append(zs, e))
  BY <1>0, <1>2, BindAppend, AppendIsConcat
<1> HIDE DEF P
<1>3. \A zs \in Seq(E) : P(zs)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P, unit

THEOREM Associativity ==
  ASSUME NEW E, NEW A, NEW B, NEW g \in [E -> Seq(A)], NEW h \in [A -> Seq(B)], NEW xs \in Seq(E)
  PROVE  Bind(h, A, B, Bind(g, E, A, xs)) = Bind([e \in E |-> Bind(h, A, B, g[e])], E, B, xs)
<1> DEFINE k == [e \in E |-> Bind(h, A, B, g[e])]
           P(zs) == Bind(h, A, B, Bind(g, E, A, zs)) = Bind(k, E, B, zs)
<1>0. k \in [E -> Seq(B)] /\ \A e \in E : k[e] = Bind(h, A, B, g[e])
  BY BindFold
<1> HIDE DEF k
<1>1. P(<<>>)
  BY BindEmpty
<1>2. ASSUME NEW zs \in Seq(E), NEW e \in E, P(zs) PROVE P(Append(zs, e))
  <2>1. Bind(h, A, B, Bind(g, E, A, Append(zs, e))) =
          Bind(h, A, B, Bind(g, E, A, zs)) \o Bind(h, A, B, g[e])
    BY BindAppend, BindConcat, BindFold
  <2> QED BY <1>0, <1>2, <2>1, BindAppend
<1> HIDE DEF P
<1>3. \A zs \in Seq(E) : P(zs)
  BY <1>1, <1>2, SequencesInductionAppend, Isa
<1> QED BY <1>3 DEF P, k
===============================================================================
