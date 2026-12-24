-------------------------------- MODULE Chunks --------------------------------
(***************************************************************************)
(* The pure operators of Stream and the sinks as folds.  An operator keeps *)
(* a state st and the elements out it has emitted, and reads its input a   *)
(* chunk at a time.  The promise is that the chunks don't matter: the      *)
(* result is a function of the elements alone.  ChunksProofs proves it for *)
(* every operator that is a fold, and what the operators below compute.    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Elem, MaxLen, MaxChunks

(* f is a function on pairs of a state and an element.                     *)
Fold(f, s, xs) ==
  LET r[n \in Nat] == IF n = 0 THEN s ELSE f[<<r[n - 1], xs[n]>>]
  IN  r[Len(xs)]

(* The states of an operator are S, and its elements E.  This is what the  *)
(* source does: it folds the elements of each chunk from the state that    *)
(* the chunk before it left.                                               *)
Chunkwise(f, S, E) == [z \in S \X Seq(E) |-> Fold(f, z[1], z[2])]

FoldChunks(f, S, E, s, chunks) == Fold(Chunkwise(f, S, E), s, chunks)

Concat(E) == [z \in Seq(E) \X Seq(E) |-> z[1] \o z[2]]

Flat(E, chunks) == Fold(Concat(E), <<>>, chunks)

Min(a, b) == IF a <= b THEN a ELSE b

States(S, A) == [st : S, out : Seq(A)]

Start(st) == [st |-> st, out |-> <<>>]

-------------------------------------------------------------------------------
(* The operators, with elements in E and results in A.                     *)

Map(g, E, A) == [z \in States({0}, A) \X E |->
  [z[1] EXCEPT !.out = Append(@, g[z[2]])]]

FlatMap(g, E, A) == [z \in States({0}, A) \X E |->
  [z[1] EXCEPT !.out = @ \o g[z[2]]]]

Bind(g, E, A, xs) == Fold(FlatMap(g, E, A), Start(0), xs).out

(* st counts the elements that were taken, or dropped.                     *)
Take(n, E) == [z \in States(Nat, E) \X E |->
  IF z[1].st >= n THEN z[1]
  ELSE [st |-> z[1].st + 1, out |-> Append(z[1].out, z[2])]]

Drop(n, E) == [z \in States(Nat, E) \X E |->
  IF z[1].st < n THEN [z[1] EXCEPT !.st = @ + 1]
  ELSE [z[1] EXCEPT !.out = Append(@, z[2])]]

(* st says whether the operator still takes, or drops.                     *)
TakeWhile(p, E) == [z \in States(BOOLEAN, E) \X E |->
  IF z[1].st /\ p[z[2]] THEN [z[1] EXCEPT !.out = Append(@, z[2])]
  ELSE [z[1] EXCEPT !.st = FALSE]]

DropWhile(p, E) == [z \in States(BOOLEAN, E) \X E |->
  IF z[1].st /\ p[z[2]] THEN z[1]
  ELSE [st |-> FALSE, out |-> Append(z[1].out, z[2])]]

(* st is the group that isn't full.                                        *)
Grouped(n, E) == [z \in States(Seq(E), Seq(E)) \X E |->
  IF Len(z[1].st) + 1 < n THEN [z[1] EXCEPT !.st = Append(@, z[2])]
  ELSE [st |-> <<>>, out |-> Append(z[1].out, Append(z[1].st, z[2]))]]

(* st is the state of the user, and out has every state but the first.     *)
Scan(g, E, S) == [z \in States(S, S) \X E |->
  LET next == g[<<z[1].st, z[2]>>]
  IN  [st |-> next, out |-> Append(z[1].out, next)]]

-------------------------------------------------------------------------------
(* A finite instance: TLC checks the laws on every chunking of up to MaxLen *)
(* elements into at most MaxChunks chunks.                                  *)
VARIABLE chunks

UpTo(S, n) == UNION {[1..k -> S] : k \in 0..n}

Init ==
  \E xs \in UpTo(Elem, MaxLen), cuts \in [1..MaxChunks -> 0..MaxLen] :
    /\ cuts[MaxChunks] = Len(xs)
    /\ \A i \in 1..(MaxChunks - 1) : cuts[i] <= cuts[i + 1]
    /\ chunks = [i \in 1..MaxChunks |->
         SubSeq(xs, IF i = 1 THEN 1 ELSE cuts[i - 1] + 1, cuts[i])]

Next == UNCHANGED chunks

Spec == Init /\ [][Next]_chunks

(* The least index whose element doesn't satisfy p, or the length plus 1.  *)
FirstNot(p, xs) ==
  IF \E i \in 1..Len(xs) : ~p[xs[i]]
    THEN CHOOSE i \in 1..Len(xs) : ~p[xs[i]] /\ \A j \in 1..(i - 1) : p[xs[j]]
    ELSE Len(xs) + 1

TakeLaw == \A n \in 0..(MaxLen + 1) :
  FoldChunks(Take(n, Elem), States(Nat, Elem), Elem, Start(0), chunks).out =
    SubSeq(Flat(Elem, chunks), 1, Min(n, Len(Flat(Elem, chunks))))

DropLaw == \A n \in 0..(MaxLen + 1) :
  FoldChunks(Drop(n, Elem), States(Nat, Elem), Elem, Start(0), chunks).out =
    SubSeq(Flat(Elem, chunks), n + 1, Len(Flat(Elem, chunks)))

WhileLaw == \A p \in [Elem -> BOOLEAN] :
  LET xs == Flat(Elem, chunks)
      end == FirstNot(p, xs)
  IN  /\ FoldChunks(TakeWhile(p, Elem), States(BOOLEAN, Elem), Elem, Start(TRUE), chunks).out = SubSeq(xs, 1, end - 1)
      /\ FoldChunks(DropWhile(p, Elem), States(BOOLEAN, Elem), Elem, Start(TRUE), chunks).out = SubSeq(xs, end, Len(xs))

GroupedLaw == \A n \in 1..(MaxLen + 1) :
  LET end == FoldChunks(Grouped(n, Elem), States(Seq(Elem), Seq(Elem)), Elem, Start(<<>>), chunks)
  IN  /\ Flat(Elem, end.out) \o end.st = Flat(Elem, chunks)
      /\ \A i \in 1..Len(end.out) : Len(end.out[i]) = n
      /\ Len(end.st) < n

Stutter(x) == IF x = 1 THEN <<1, 1>> ELSE <<>>
Swap(x) == <<3 - x, x>>

MonadLaw ==
  LET xs == Flat(Elem, chunks)
      g == [x \in Elem |-> Stutter(x)]
      h == [x \in Elem |-> Swap(x)]
  IN  /\ Bind([x \in Elem |-> <<x>>], Elem, Elem, xs) = xs
      /\ Bind(h, Elem, Elem, Bind(g, Elem, Elem, xs)) =
           Bind([x \in Elem |-> Bind(h, Elem, Elem, g[x])], Elem, Elem, xs)
===============================================================================
