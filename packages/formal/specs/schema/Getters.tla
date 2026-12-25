------------------------------ MODULE Getters -------------------------------
(***************************************************************************)
(* Composition in effect/SchemaGetter and effect/SchemaTransformation. A  *)
(* getter reads an optional value and gives an optional value or fails.   *)
(* `compose` makes one function out of two getters of any of five kinds,  *)
(* and has to give what running one after the other gives.  Values,       *)
(* failures and functions are unbounded.                                   *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Value, Issue

Option == [kind : {"none"}] \cup [kind : {"some"}, value : Value]
None == [kind |-> "none"]
Some(v) == [kind |-> "some", value |-> v]
MapOption(o, f) == IF o.kind = "none" THEN None ELSE Some(f[o.value])

(* An effect that ends with an option, or with a value for the getters that only see present ones. *)
Exits(A) == [ok : {TRUE}, result : A] \cup [ok : {FALSE}, issue : Issue]
Ok(a) == [ok |-> TRUE, result |-> a]
FlatMap(exit, F(_)) == IF exit.ok THEN F(exit.result) ELSE exit
MapExit(exit, F(_)) == IF exit.ok THEN Ok(F(exit.result)) ELSE exit

Passthrough == [kind : {"passthrough"}]
Transform == [kind : {"transform"}, f : [Value -> Value]]
TransformOptional == [kind : {"optional"}, f : [Option -> Option]]
TransformEffect == [kind : {"effect"}, f : [Value -> Exits(Value)]]
TransformOptionalEffect == [kind : {"optionalEffect"}, f : [Option -> Exits(Option)]]
Getter == Passthrough \cup Transform \cup TransformOptional \cup TransformEffect \cup TransformOptionalEffect

Run(g, o) ==
  CASE g.kind = "passthrough" -> Ok(o)
    [] g.kind = "transform" -> Ok(MapOption(o, g.f))
    [] g.kind = "optional" -> Ok(g.f[o])
    [] g.kind = "effect" -> IF o.kind = "none" THEN Ok(None) ELSE MapExit(g.f[o.value], Some)
    [] g.kind = "optionalEffect" -> g.f[o]

InOrder(g, h, o) == LET Second(p) == Run(h, p) IN FlatMap(Run(g, o), Second)

Slow(g, h) == [kind |-> "optionalEffect", f |-> [o \in Option |-> InOrder(g, h, o)]]

Compose(g, h) ==
  CASE g.kind = "passthrough" -> h
    [] g.kind # "passthrough" /\ h.kind = "passthrough" -> g
    [] g.kind = "transform" /\ h.kind = "transform" ->
         [kind |-> "transform", f |-> [v \in Value |-> h.f[g.f[v]]]]
    [] g.kind = "transform" /\ h.kind = "optional" ->
         [kind |-> "optional", f |-> [o \in Option |-> h.f[MapOption(o, g.f)]]]
    [] g.kind = "transform" /\ h.kind = "effect" ->
         [kind |-> "effect", f |-> [v \in Value |-> h.f[g.f[v]]]]
    [] g.kind = "optional" /\ h.kind = "transform" ->
         [kind |-> "optional", f |-> [o \in Option |-> MapOption(g.f[o], h.f)]]
    [] g.kind = "optional" /\ h.kind = "optional" ->
         [kind |-> "optional", f |-> [o \in Option |-> h.f[g.f[o]]]]
    [] g.kind = "effect" /\ h.kind = "transform" ->
         [kind |-> "effect", f |-> [v \in Value |-> LET F(w) == h.f[w] IN MapExit(g.f[v], F)]]
    [] g.kind = "effect" /\ h.kind = "effect" ->
         [kind |-> "effect", f |-> [v \in Value |-> LET F(w) == h.f[w] IN FlatMap(g.f[v], F)]]
    [] \/ g.kind = "transform" /\ h.kind = "optionalEffect"
       \/ g.kind = "optional" /\ h.kind \in {"effect", "optionalEffect"}
       \/ g.kind = "effect" /\ h.kind \in {"optional", "optionalEffect"}
       \/ g.kind = "optionalEffect" /\ h.kind # "passthrough" -> Slow(g, h)

(* A transformation is a getter for each way. *)
Transformation == [decode : Getter, encode : Getter]
Flip(t) == [decode |-> t.encode, encode |-> t.decode]
ComposeTransformation(s, t) == [decode |-> Compose(s.decode, t.decode), encode |-> Compose(t.encode, s.encode)]

ComposeRunsInOrder ==
  \A g, h \in Getter : Compose(g, h) \in Getter /\ \A o \in Option : Run(Compose(g, h), o) = InOrder(g, h, o)
ComposeIsAssociative ==
  \A g, h, k \in Getter : \A o \in Option : Run(Compose(Compose(g, h), k), o) = Run(Compose(g, Compose(h, k)), o)
FlipReverses ==
  \A s, t \in Transformation :
    /\ Flip(Flip(s)) = s
    /\ Flip(ComposeTransformation(s, t)) = ComposeTransformation(Flip(t), Flip(s))
(* What two transformations each bring back, their composition brings back. *)
BringsBack(t, o) == InOrder(t.encode, t.decode, o) = Ok(o)
RoundTripsCompose ==
  \A s, t \in Transformation : \A o \in Option :
    /\ BringsBack(t, o)
    /\ \A p \in Option : Run(t.encode, o) = Ok(p) => BringsBack(s, p)
    => BringsBack(ComposeTransformation(s, t), o)
=============================================================================
