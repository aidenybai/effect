-------------------------------- MODULE Optic --------------------------------
(***************************************************************************)
(* The composition of effect/Optic, for any sets of sources and focuses.  *)
(* A result is <<value>> when it succeeds and <<>> when it fails.  Optic  *)
(* promises round trips for an Iso, "get(set(a)) === a and set(get(s))    *)
(* equals s", and that a composition focuses through both of its parts.   *)
(* These are the usual laws of each kind, and composition keeps them.      *)
(***************************************************************************)
Result(X) == {<<>>} \cup {<<x>> : x \in X}

Isos(S, A) == [get : [S -> A], set : [A -> S]]
Lenses(S, A) == [get : [S -> A], replace : [A \X S -> S]]
Prisms(S, A) == [get : [S -> Result(A)], set : [A -> S]]
Optionals(S, A) == [get : [S -> Result(A)], replace : [A \X S -> Result(S)]]

LawfulIso(o, S, A) ==
  /\ \A a \in A : o.get[o.set[a]] = a
  /\ \A s \in S : o.set[o.get[s]] = s

LawfulLens(o, S, A) ==
  /\ \A a \in A, s \in S : o.get[o.replace[<<a, s>>]] = a
  /\ \A s \in S : o.replace[<<o.get[s], s>>] = s
  /\ \A a, b \in A, s \in S : o.replace[<<b, o.replace[<<a, s>>]>>] = o.replace[<<b, s>>]

LawfulPrism(o, S, A) ==
  /\ \A a \in A : o.get[o.set[a]] = <<a>>
  /\ \A a \in A, s \in S : o.get[s] = <<a>> => o.set[a] = s

LawfulOptional(o, S, A) ==
  /\ \A a \in A, s, t \in S : o.replace[<<a, s>>] = <<t>> => o.get[t] = <<a>>
  /\ \A a \in A, s \in S : o.get[s] = <<a>> => o.replace[<<a, s>>] = <<s>>
  /\ \A a, b \in A, s, t \in S : o.replace[<<a, s>>] = <<t>> => o.replace[<<b, t>>] = o.replace[<<b, s>>]

ComposeIso(o, p, S, A, B) ==
  [get |-> [s \in S |-> p.get[o.get[s]]], set |-> [b \in B |-> o.set[p.set[b]]]]

ComposeLens(o, p, S, A, B) ==
  [get |-> [s \in S |-> p.get[o.get[s]]],
   replace |-> [x \in B \X S |-> o.replace[<<p.replace[<<x[1], o.get[x[2]]>>], x[2]>>]]]

ComposePrism(o, p, S, A, B) ==
  [get |-> [s \in S |-> IF o.get[s] = <<>> THEN <<>> ELSE p.get[o.get[s][1]]],
   set |-> [b \in B |-> o.set[p.set[b]]]]

ReplaceThrough(o, p, b, s) ==
  IF o.get[s] = <<>> THEN <<>>
  ELSE LET inner == p.replace[<<b, o.get[s][1]>>]
       IN  IF inner = <<>> THEN <<>> ELSE o.replace[<<inner[1], s>>]

ComposeOptional(o, p, S, A, B) ==
  [get |-> [s \in S |-> IF o.get[s] = <<>> THEN <<>> ELSE p.get[o.get[s][1]]],
   replace |-> [x \in B \X S |-> ReplaceThrough(o, p, x[1], x[2])]]

(* Every kind is an Optional: replace of a Prism builds the source anew. *)
OfLens(o, S, A) ==
  [get |-> [s \in S |-> <<o.get[s]>>], replace |-> [x \in A \X S |-> <<o.replace[x]>>]]

OfPrism(o, S, A) ==
  [get |-> o.get, replace |-> [x \in A \X S |-> <<o.set[x[1]]>>]]
=============================================================================
