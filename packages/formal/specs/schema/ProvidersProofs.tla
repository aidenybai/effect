--------------------------- MODULE ProvidersProofs ---------------------------
EXTENDS Providers, TLAPS, SequenceTheorems

LEMMA Changes ==
  /\ Same \in Change
  /\ \A f, g \in Change : Then(f, g) \in Change
  /\ \A by \in Path : Prefix(by) \in Change
<1>1. \A by, path \in Path : by \o path \in Path BY ConcatProperties DEF Path
<1>2. QED BY <1>1 DEF Change, Same, Then, Prefix

LEMMA ThenAssociative == \A f, g, h \in Change : Then(Then(f, g), h) = Then(f, Then(g, h))
<1> SUFFICES ASSUME NEW f \in Change, NEW g \in Change, NEW h \in Change
             PROVE  Then(Then(f, g), h) = Then(f, Then(g, h))
  OBVIOUS
<1>1. \A path \in Path : f[path] \in Path BY DEF Change
<1>2. \A path \in Path : Then(Then(f, g), h)[path] = Then(f, Then(g, h))[path] BY <1>1 DEF Then
<1>3. QED BY <1>2 DEF Then

LEMMA ThenSame == \A f \in Change : Then(f, Same) = f /\ Then(Same, f) = f
<1> SUFFICES ASSUME NEW f \in Change PROVE Then(f, Same) = f /\ Then(Same, f) = f
  OBVIOUS
<1>1. \A path \in Path : f[path] \in Path BY DEF Change
<1>2. \A path \in Path : Then(f, Same)[path] = f[path] /\ Then(Same, f)[path] = f[path] BY <1>1 DEF Then, Same
<1>3. QED BY <1>2 DEF Then, Change

LEMMA Types ==
  /\ \A source \in Source, change \in Change : Make(source, change) \in Provider
  /\ \A a, b \in Provider : OrElse(a, b) \in Provider
  /\ \A a \in Provider, f \in Change : MapInput(a, f) \in Provider
  /\ Empty \in Provider
<1>1. \A source \in Source, change \in Change : Make(source, change) \in Provider
  BY DEF Make, Provider, Source, Change
<1>2. \A a, b \in Provider : OrElse(a, b) \in Provider BY DEF OrElse, Provider
<1>3. \A a \in Provider, f \in Change : MapInput(a, f) \in Provider BY Changes DEF MapInput, Provider
<1>4. Empty \in Provider BY DEF Empty, Provider, Found
<1>5. QED BY <1>1, <1>2, <1>3, <1>4

LEMMA Extensional ==
  ASSUME NEW a \in Provider, NEW b \in Provider,
         \A f \in Change, path \in Path : a[f][path] = b[f][path]
  PROVE  a = b
<1>1. ASSUME NEW f \in Change PROVE a[f] = b[f]
  <2>1. a[f] \in [Path -> Found] /\ b[f] \in [Path -> Found] BY DEF Provider
  <2>2. QED BY <2>1
<1>2. QED BY <1>1 DEF Provider

THEOREM OrElseLaws ==
  /\ \A a, b, c \in Provider : OrElse(OrElse(a, b), c) = OrElse(a, OrElse(b, c))
  /\ \A a \in Provider : OrElse(a, Empty) = a /\ OrElse(Empty, a) = a /\ OrElse(a, a) = a
<1>1. ASSUME NEW a \in Provider, NEW b \in Provider, NEW c \in Provider
      PROVE  OrElse(OrElse(a, b), c) = OrElse(a, OrElse(b, c))
  <2>1. \A f \in Change, path \in Path :
          OrElse(OrElse(a, b), c)[f][path] = OrElse(a, OrElse(b, c))[f][path]
    BY DEF OrElse
  <2>2. OrElse(OrElse(a, b), c) \in Provider /\ OrElse(a, OrElse(b, c)) \in Provider BY Types
  <2>3. QED BY <2>1, <2>2, Extensional
<1>2. ASSUME NEW a \in Provider PROVE OrElse(a, Empty) = a /\ OrElse(Empty, a) = a /\ OrElse(a, a) = a
  <2>1. \A f \in Change, path \in Path : /\ OrElse(a, Empty)[f][path] = a[f][path]
                                         /\ OrElse(Empty, a)[f][path] = a[f][path]
                                         /\ OrElse(a, a)[f][path] = a[f][path]
    BY DEF OrElse, Empty
  <2>2. OrElse(a, Empty) \in Provider /\ OrElse(Empty, a) \in Provider /\ OrElse(a, a) \in Provider BY Types
  <2>3. QED BY <2>1, <2>2, Extensional
<1>3. QED BY <1>1, <1>2

(* "The primary wins", and the fallback answers only where the primary has nothing. *)
THEOREM OrElseLoads ==
  \A a, b \in Provider, path \in Path :
    Load(OrElse(a, b), path) = IF Load(a, path) # <<>> THEN Load(a, path) ELSE Load(b, path)
BY Changes DEF Load, OrElse

(* "The transformation is applied to each operand." *)
THEOREM MapInputDistributes ==
  \A a, b \in Provider, f \in Change : MapInput(OrElse(a, b), f) = OrElse(MapInput(a, f), MapInput(b, f))
<1> SUFFICES ASSUME NEW a \in Provider, NEW b \in Provider, NEW f \in Change
             PROVE  MapInput(OrElse(a, b), f) = OrElse(MapInput(a, f), MapInput(b, f))
  OBVIOUS
<1>1. \A g \in Change : Then(f, g) \in Change BY Changes
<1>2. \A g \in Change, path \in Path :
        MapInput(OrElse(a, b), f)[g][path] = OrElse(MapInput(a, f), MapInput(b, f))[g][path]
  BY <1>1 DEF MapInput, OrElse
<1>3. MapInput(OrElse(a, b), f) \in Provider /\ OrElse(MapInput(a, f), MapInput(b, f)) \in Provider BY Types
<1>4. QED BY <1>2, <1>3, Extensional

(* "Later provider transformations run after earlier ones." *)
THEOREM MapInputComposes ==
  /\ \A a \in Provider, f, g \in Change : MapInput(MapInput(a, f), g) = MapInput(a, Then(f, g))
  /\ \A a \in Provider : MapInput(a, Same) = a
<1>1. ASSUME NEW a \in Provider, NEW f \in Change, NEW g \in Change
      PROVE  MapInput(MapInput(a, f), g) = MapInput(a, Then(f, g))
  <2>1. \A h \in Change : MapInput(MapInput(a, f), g)[h] = MapInput(a, Then(f, g))[h]
    <3> TAKE h \in Change
    <3>1. Then(g, h) \in Change /\ Then(f, g) \in Change BY Changes
    <3>2. MapInput(MapInput(a, f), g)[h] = a[Then(f, Then(g, h))] BY <3>1 DEF MapInput
    <3>3. MapInput(a, Then(f, g))[h] = a[Then(Then(f, g), h)] BY <3>1 DEF MapInput
    <3>4. QED BY <3>2, <3>3, ThenAssociative
  <2>2. QED BY <2>1 DEF MapInput
<1>2. ASSUME NEW a \in Provider PROVE MapInput(a, Same) = a
  <2>1. \A h \in Change : MapInput(a, Same)[h] = a[h] BY ThenSame DEF MapInput
  <2>2. QED BY <2>1 DEF MapInput, Provider
<1>3. QED BY <1>1, <1>2

(* The source sees the path after the provider's own transformation and then the new one. *)
THEOREM MakeMapsInput ==
  \A source \in Source, change, f \in Change : MapInput(Make(source, change), f) = Make(source, Then(change, f))
<1> SUFFICES ASSUME NEW source \in Source, NEW change \in Change, NEW f \in Change
             PROVE  MapInput(Make(source, change), f) = Make(source, Then(change, f))
  OBVIOUS
<1>1. \A path \in Path : change[path] \in Path BY DEF Change
<1>2. \A g \in Change, path \in Path :
        MapInput(Make(source, change), f)[g][path] = Make(source, Then(change, f))[g][path]
  <2> TAKE g \in Change, path \in Path
  <2>1. Then(f, g) \in Change BY Changes
  <2>2. MapInput(Make(source, change), f)[g][path] = source[Then(f, g)[change[path]]] BY <2>1 DEF MapInput, Make
  <2>3. QED BY <1>1, <2>2 DEF Make, Then
<1>3. MapInput(Make(source, change), f) \in Provider /\ Make(source, Then(change, f)) \in Provider
  BY Types, Changes
<1>4. QED BY <1>2, <1>3, Extensional

(* "A later `nested` becomes the outer prefix." *)
THEOREM NestedComposes ==
  /\ \A a \in Provider, inner, outer \in Path : Nested(Nested(a, inner), outer) = Nested(a, outer \o inner)
  /\ \A a \in Provider : Nested(a, <<>>) = a
  /\ \A a, b \in Provider, by \in Path : Nested(OrElse(a, b), by) = OrElse(Nested(a, by), Nested(b, by))
<1>1. ASSUME NEW inner \in Path, NEW outer \in Path
      PROVE  Then(Prefix(inner), Prefix(outer)) = Prefix(outer \o inner)
  <2>1. \A path \in Path : inner \o path \in Path /\ outer \o (inner \o path) = (outer \o inner) \o path
    BY ConcatProperties, ConcatAssociative DEF Path
  <2>2. QED BY <2>1 DEF Then, Prefix
<1>2. Prefix(<<>>) = Same
  <2>1. \A path \in Path : <<>> \o path = path BY ConcatEmptySeq DEF Path
  <2>2. QED BY <2>1 DEF Prefix, Same
<1>3. <<>> \in Path BY DEF Path
<1>4. QED BY <1>1, <1>2, MapInputComposes, MapInputDistributes, Changes DEF Nested

THEOREM NestedLoads ==
  \A source \in Source, by, path \in Path : Load(Nested(Make(source, Same), by), path) = source[by \o path]
<1> SUFFICES ASSUME NEW source \in Source, NEW by \in Path, NEW path \in Path
             PROVE  Load(Nested(Make(source, Same), by), path) = source[by \o path]
  OBVIOUS
<1>1. Nested(Make(source, Same), by) = Make(source, Prefix(by))
  BY MakeMapsInput, Changes, ThenSame DEF Nested
<1>2. by \o path \in Path BY ConcatProperties DEF Path
<1>3. QED BY <1>1, <1>2, Changes DEF Load, Make, Same, Prefix
=============================================================================
