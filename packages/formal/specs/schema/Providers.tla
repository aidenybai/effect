------------------------------ MODULE Providers ------------------------------
(***************************************************************************)
(* The combinators of effect/ConfigProvider for any source, any paths and *)
(* any path functions.  A provider is what its interface can tell: the    *)
(* node it loads at each path once `f` is applied after its own           *)
(* transformations, which is `provider.mapInput(f).load(path)`.  A node   *)
(* is <<node>> and an absent one <<>>.                                     *)
(***************************************************************************)
EXTENDS Sequences

CONSTANTS Segment, Node

Path == Seq(Segment)
Found == {<<>>} \cup {<<node>> : node \in Node}
Change == [Path -> Path]
Source == [Path -> Found]
Provider == [Change -> [Path -> Found]]

Same == [path \in Path |-> path]
Then(first, second) == [path \in Path |-> second[first[path]]]
Prefix(by) == [path \in Path |-> by \o path]

(* `make`, after the transformation it has collected so far. *)
Make(source, change) == [f \in Change |-> [path \in Path |-> source[f[change[path]]]]]
OrElse(a, b) == [f \in Change |-> [path \in Path |-> IF a[f][path] # <<>> THEN a[f][path] ELSE b[f][path]]]
MapInput(a, f) == [g \in Change |-> a[Then(f, g)]]
Nested(a, by) == MapInput(a, Prefix(by))
Load(a, path) == a[Same][path]
Empty == [f \in Change |-> [path \in Path |-> <<>>]]
=============================================================================
