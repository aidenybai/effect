--------------------------- MODULE GettersProofs ----------------------------
EXTENDS Getters, TLAPS

LEMMA SomeType == ASSUME NEW v \in Value PROVE Some(v) \in Option /\ Some(v).kind = "some" /\ Some(v).value = v
BY DEF Some, Option
LEMMA NoneType == None \in Option /\ None.kind = "none" BY DEF None, Option

LEMMA OptionCases ==
  ASSUME NEW o \in Option
  PROVE  (o.kind = "none" /\ o = None) \/ (o.kind = "some" /\ o.value \in Value /\ o = Some(o.value))
BY DEF Option, None, Some

LEMMA MapOptionType ==
  ASSUME NEW o \in Option, NEW f \in [Value -> Value]
  PROVE  /\ MapOption(o, f) \in Option
         /\ o.kind = "none" => MapOption(o, f) = None
         /\ o.kind = "some" => MapOption(o, f) = Some(f[o.value])
BY OptionCases, NoneType, SomeType DEF MapOption

LEMMA OkFacts == ASSUME NEW A, NEW a \in A PROVE Ok(a) \in Exits(A) /\ Ok(a).ok /\ Ok(a).result = a
BY DEF Ok, Exits

LEMMA ExitCases ==
  ASSUME NEW A, NEW e \in Exits(A)
  PROVE  (e.ok = TRUE /\ e.result \in A /\ e = Ok(e.result)) \/ (e.ok = FALSE /\ \A B : e \in Exits(B))
BY DEF Exits, Ok

LEMMA GetterCases ==
  ASSUME NEW g \in Getter
  PROVE  \/ g.kind = "passthrough"
         \/ g.kind = "transform" /\ g.f \in [Value -> Value]
         \/ g.kind = "optional" /\ g.f \in [Option -> Option]
         \/ g.kind = "effect" /\ g.f \in [Value -> Exits(Value)]
         \/ g.kind = "optionalEffect" /\ g.f \in [Option -> Exits(Option)]
BY DEF Getter, Passthrough, Transform, TransformOptional, TransformEffect, TransformOptionalEffect

LEMMA RunEach ==
  ASSUME NEW g, NEW o
  PROVE  /\ g.kind = "passthrough" => Run(g, o) = Ok(o)
         /\ g.kind = "transform" => Run(g, o) = Ok(MapOption(o, g.f))
         /\ g.kind = "optional" => Run(g, o) = Ok(g.f[o])
         /\ g.kind = "effect" => Run(g, o) = IF o.kind = "none" THEN Ok(None) ELSE MapExit(g.f[o.value], Some)
         /\ g.kind = "optionalEffect" => Run(g, o) = g.f[o]
BY DEF Run

LEMMA MapSomeType == ASSUME NEW e \in Exits(Value) PROVE MapExit(e, Some) \in Exits(Option)
<1>1. CASE e.ok = TRUE BY <1>1, ExitCases, SomeType, OkFacts DEF MapExit
<1>2. CASE e.ok = FALSE BY <1>2, ExitCases DEF MapExit
<1>3. QED BY <1>1, <1>2, ExitCases

LEMMA RunType == ASSUME NEW g \in Getter, NEW o \in Option PROVE Run(g, o) \in Exits(Option)
<1>1. CASE g.kind = "passthrough" BY <1>1, RunEach, OkFacts
<1>2. CASE g.kind = "transform" BY <1>2, RunEach, OkFacts, GetterCases, MapOptionType
<1>3. CASE g.kind = "optional" BY <1>3, RunEach, OkFacts, GetterCases
<1>4. CASE g.kind = "effect"
  <2>1. o.kind = "none" => Run(g, o) = Ok(None) BY <1>4, RunEach
  <2>2. o.kind = "some" => Run(g, o) = MapExit(g.f[o.value], Some) BY <1>4, RunEach
  <2>3. o.kind = "some" => g.f[o.value] \in Exits(Value) BY <1>4, GetterCases, OptionCases
  <2>4. QED BY <2>1, <2>2, <2>3, OptionCases, OkFacts, NoneType, MapSomeType
<1>5. CASE g.kind = "optionalEffect" BY <1>5, RunEach, GetterCases
<1>6. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, GetterCases

LEMMA InOrderEach ==
  ASSUME NEW g \in Getter, NEW h \in Getter, NEW o \in Option
  PROVE  /\ InOrder(g, h, o) \in Exits(Option)
         /\ Run(g, o).ok = TRUE => InOrder(g, h, o) = Run(h, Run(g, o).result)
         /\ Run(g, o).ok = FALSE => InOrder(g, h, o) = Run(g, o)
<1>1. Run(g, o).ok = TRUE => InOrder(g, h, o) = Run(h, Run(g, o).result) BY DEF InOrder, FlatMap
<1>2. Run(g, o).ok = FALSE => InOrder(g, h, o) = Run(g, o) BY DEF InOrder, FlatMap
<1>3. Run(g, o) \in Exits(Option) BY RunType
<1>4. InOrder(g, h, o) \in Exits(Option)
  <2>1. CASE Run(g, o).ok = TRUE
    <3>1. Run(g, o).result \in Option BY <1>3, <2>1, ExitCases
    <3>2. QED BY <1>1, <2>1, <3>1, RunType
  <2>2. CASE Run(g, o).ok = FALSE BY <1>2, <1>3, <2>2
  <2>3. QED BY <1>3, <2>1, <2>2, ExitCases
<1>5. QED BY <1>1, <1>2, <1>4

LEMMA SlowIsRight ==
  ASSUME NEW g \in Getter, NEW h \in Getter
  PROVE  Slow(g, h) \in Getter /\ \A o \in Option : Run(Slow(g, h), o) = InOrder(g, h, o)
<1>1. [o \in Option |-> InOrder(g, h, o)] \in [Option -> Exits(Option)] BY InOrderEach
<1>2. Slow(g, h).kind = "optionalEffect" /\ Slow(g, h).f = [o \in Option |-> InOrder(g, h, o)] BY DEF Slow
<1>3. Slow(g, h) \in Getter BY <1>1 DEF Slow, Getter, TransformOptionalEffect
<1>4. QED BY <1>2, <1>3, RunEach

THEOREM Order == ComposeRunsInOrder
<1> SUFFICES ASSUME NEW g \in Getter, NEW h \in Getter
             PROVE  Compose(g, h) \in Getter /\ \A o \in Option : Run(Compose(g, h), o) = InOrder(g, h, o)
    BY DEF ComposeRunsInOrder
<1>1. CASE g.kind = "passthrough"
  <2>1. Compose(g, h) = h BY <1>1 DEF Compose
  <2>2. ASSUME NEW o \in Option PROVE InOrder(g, h, o) = Run(h, o)
    <3>1. Run(g, o) = Ok(o) BY <1>1, RunEach
    <3>2. Ok(o).ok = TRUE /\ Ok(o).result = o BY DEF Ok
    <3>3. QED BY <3>1, <3>2, InOrderEach
  <2>3. QED BY <2>1, <2>2
<1>2. CASE g.kind # "passthrough" /\ h.kind = "passthrough"
  <2>1. Compose(g, h) = g BY <1>2 DEF Compose
  <2>2. ASSUME NEW o \in Option PROVE InOrder(g, h, o) = Run(g, o)
    <3>1. Run(g, o) \in Exits(Option) BY RunType
    <3>2. Run(h, Run(g, o).result) = Ok(Run(g, o).result) BY <1>2, RunEach
    <3>3. QED BY <3>1, <3>2, InOrderEach, ExitCases
  <2>3. QED BY <2>1, <2>2
<1>3. CASE g.kind = "transform" /\ h.kind = "transform"
  <2> DEFINE f == [v \in Value |-> h.f[g.f[v]]]
             c == [kind |-> "transform", f |-> f]
  <2>1. Compose(g, h) = c BY <1>3 DEF Compose
  <2>2. g.f \in [Value -> Value] /\ h.f \in [Value -> Value] /\ f \in [Value -> Value] BY <1>3, GetterCases
  <2>3. c \in Getter BY <2>2 DEF Getter, Transform
  <2>4. ASSUME NEW o \in Option PROVE Run(c, o) = InOrder(g, h, o)
    <3>1. Run(c, o) = Ok(MapOption(o, f)) BY RunEach
    <3>2. Run(g, o) = Ok(MapOption(o, g.f)) BY <1>3, RunEach
    <3>3. InOrder(g, h, o) = Run(h, MapOption(o, g.f)) BY <3>2, InOrderEach DEF Ok
    <3>4. Run(h, MapOption(o, g.f)) = Ok(MapOption(MapOption(o, g.f), h.f)) BY <1>3, RunEach
    <3>5. MapOption(MapOption(o, g.f), h.f) = MapOption(o, f)
      <4>1. CASE o.kind = "none" BY <2>2, <4>1, MapOptionType, NoneType
      <4>2. CASE o.kind = "some"
        <5>1. o.value \in Value /\ g.f[o.value] \in Value BY <2>2, <4>2, OptionCases
        <5>2. MapOption(o, g.f) = Some(g.f[o.value]) /\ MapOption(o, f) = Some(f[o.value]) BY <2>2, <4>2, MapOptionType
        <5>3. MapOption(Some(g.f[o.value]), h.f) = Some(h.f[g.f[o.value]]) BY <2>2, <5>1, SomeType, MapOptionType
        <5>4. QED BY <5>1, <5>2, <5>3
      <4>3. QED BY <4>1, <4>2, OptionCases
    <3>6. QED BY <3>1, <3>3, <3>4, <3>5
  <2>5. QED BY <2>1, <2>3, <2>4
<1>4. CASE g.kind = "transform" /\ h.kind = "optional"
  <2> DEFINE f == [o \in Option |-> h.f[MapOption(o, g.f)]]
             c == [kind |-> "optional", f |-> f]
  <2>1. Compose(g, h) = c BY <1>4 DEF Compose
  <2>2. g.f \in [Value -> Value] /\ h.f \in [Option -> Option] BY <1>4, GetterCases
  <2>3. f \in [Option -> Option] BY <2>2, MapOptionType
  <2>4. c \in Getter BY <2>3 DEF Getter, TransformOptional
  <2>5. ASSUME NEW o \in Option PROVE Run(c, o) = InOrder(g, h, o)
    <3>1. Run(c, o) = Ok(f[o]) BY RunEach
    <3>2. Run(g, o) = Ok(MapOption(o, g.f)) BY <1>4, RunEach
    <3>3. InOrder(g, h, o) = Run(h, MapOption(o, g.f)) BY <3>2, InOrderEach DEF Ok
    <3>4. QED BY <1>4, <3>1, <3>3, RunEach
  <2>6. QED BY <2>1, <2>4, <2>5
<1>5. CASE g.kind = "transform" /\ h.kind = "effect"
  <2> DEFINE f == [v \in Value |-> h.f[g.f[v]]]
             c == [kind |-> "effect", f |-> f]
  <2>1. Compose(g, h) = c BY <1>5 DEF Compose
  <2>2. g.f \in [Value -> Value] /\ h.f \in [Value -> Exits(Value)] /\ f \in [Value -> Exits(Value)] BY <1>5, GetterCases
  <2>3. c \in Getter BY <2>2 DEF Getter, TransformEffect
  <2>4. ASSUME NEW o \in Option PROVE Run(c, o) = InOrder(g, h, o)
    <3>1. Run(g, o) = Ok(MapOption(o, g.f)) BY <1>5, RunEach
    <3>2. InOrder(g, h, o) = Run(h, MapOption(o, g.f)) BY <3>1, InOrderEach DEF Ok
    <3>3. CASE o.kind = "none"
      <4>1. MapOption(o, g.f) = None BY <2>2, <3>3, MapOptionType
      <4>2. Run(h, None) = Ok(None) BY <1>5, RunEach, NoneType
      <4>3. Run(c, o) = Ok(None) BY <3>3, RunEach
      <4>4. QED BY <3>2, <4>1, <4>2, <4>3
    <3>4. CASE o.kind = "some"
      <4>1. o.value \in Value /\ g.f[o.value] \in Value BY <2>2, <3>4, OptionCases
      <4>2. MapOption(o, g.f) = Some(g.f[o.value]) BY <2>2, <3>4, MapOptionType
      <4>3. Run(h, Some(g.f[o.value])) = MapExit(h.f[g.f[o.value]], Some) BY <1>5, <4>1, RunEach, SomeType
      <4>4. Run(c, o) = MapExit(f[o.value], Some) BY <3>4, RunEach
      <4>5. QED BY <3>2, <4>1, <4>2, <4>3, <4>4
    <3>5. QED BY <3>3, <3>4, OptionCases
  <2>5. QED BY <2>1, <2>3, <2>4
<1>6. CASE g.kind = "optional" /\ h.kind = "transform"
  <2> DEFINE f == [o \in Option |-> MapOption(g.f[o], h.f)]
             c == [kind |-> "optional", f |-> f]
  <2>1. Compose(g, h) = c BY <1>6 DEF Compose
  <2>2. g.f \in [Option -> Option] /\ h.f \in [Value -> Value] BY <1>6, GetterCases
  <2>3. f \in [Option -> Option] BY <2>2, MapOptionType
  <2>4. c \in Getter BY <2>3 DEF Getter, TransformOptional
  <2>5. ASSUME NEW o \in Option PROVE Run(c, o) = InOrder(g, h, o)
    <3>1. Run(c, o) = Ok(f[o]) BY RunEach
    <3>2. Run(g, o) = Ok(g.f[o]) BY <1>6, RunEach
    <3>3. InOrder(g, h, o) = Run(h, g.f[o]) BY <3>2, InOrderEach DEF Ok
    <3>4. QED BY <1>6, <3>1, <3>3, RunEach
  <2>6. QED BY <2>1, <2>4, <2>5
<1>7. CASE g.kind = "optional" /\ h.kind = "optional"
  <2> DEFINE f == [o \in Option |-> h.f[g.f[o]]]
             c == [kind |-> "optional", f |-> f]
  <2>1. Compose(g, h) = c BY <1>7 DEF Compose
  <2>2. g.f \in [Option -> Option] /\ h.f \in [Option -> Option] /\ f \in [Option -> Option] BY <1>7, GetterCases
  <2>3. c \in Getter BY <2>2 DEF Getter, TransformOptional
  <2>4. ASSUME NEW o \in Option PROVE Run(c, o) = InOrder(g, h, o)
    <3>1. Run(c, o) = Ok(f[o]) BY RunEach
    <3>2. Run(g, o) = Ok(g.f[o]) BY <1>7, RunEach
    <3>3. InOrder(g, h, o) = Run(h, g.f[o]) BY <3>2, InOrderEach DEF Ok
    <3>4. QED BY <1>7, <3>1, <3>3, RunEach
  <2>5. QED BY <2>1, <2>3, <2>4
<1>8. CASE g.kind = "effect" /\ h.kind = "transform"
  <2> DEFINE F(w) == h.f[w]
             f == [v \in Value |-> MapExit(g.f[v], F)]
             c == [kind |-> "effect", f |-> f]
  <2>1. Compose(g, h) = c BY <1>8 DEF Compose
  <2>2. g.f \in [Value -> Exits(Value)] /\ h.f \in [Value -> Value] BY <1>8, GetterCases
  <2>3. ASSUME NEW v \in Value
        PROVE /\ MapExit(g.f[v], F) \in Exits(Value)
              /\ g.f[v].ok = TRUE => MapExit(g.f[v], F) = Ok(h.f[g.f[v].result]) /\ g.f[v].result \in Value
              /\ g.f[v].ok = FALSE => MapExit(g.f[v], F) = g.f[v]
    <3>1. g.f[v] \in Exits(Value) BY <2>2
    <3>2. CASE g.f[v].ok = TRUE BY <2>2, <3>1, <3>2, ExitCases, OkFacts DEF MapExit
    <3>3. CASE g.f[v].ok = FALSE BY <3>1, <3>3 DEF MapExit
    <3>4. QED BY <3>1, <3>2, <3>3, ExitCases
  <2>4. c \in Getter BY <2>3 DEF Getter, TransformEffect
  <2>5. ASSUME NEW o \in Option PROVE Run(c, o) = InOrder(g, h, o)
    <3>1. CASE o.kind = "none"
      <4>1. Run(c, o) = Ok(None) /\ Run(g, o) = Ok(None) BY <1>8, <3>1, RunEach
      <4>2. InOrder(g, h, o) = Run(h, None) BY <4>1, InOrderEach DEF Ok
      <4>3. Run(h, None) = Ok(None) BY <1>8, <2>2, RunEach, NoneType, MapOptionType
      <4>4. QED BY <4>1, <4>2, <4>3
    <3>2. CASE o.kind = "some"
      <4> DEFINE e == g.f[o.value]
      <4>1. o.value \in Value /\ e \in Exits(Value) BY <2>2, <3>2, OptionCases
      <4>2. Run(c, o) = MapExit(f[o.value], Some) /\ Run(g, o) = MapExit(e, Some) BY <1>8, <3>2, RunEach
      <4>3. CASE e.ok = TRUE
        <5>1. f[o.value] = Ok(h.f[e.result]) /\ e.result \in Value BY <2>3, <4>1, <4>3
        <5>2. Run(c, o) = Ok(Some(h.f[e.result])) BY <4>2, <5>1 DEF MapExit, Ok
        <5>3. Run(g, o) = Ok(Some(e.result)) BY <4>2, <4>3 DEF MapExit
        <5>4. InOrder(g, h, o) = Run(h, Some(e.result)) BY <5>3, InOrderEach DEF Ok
        <5>5. Run(h, Some(e.result)) = Ok(MapOption(Some(e.result), h.f)) BY <1>8, RunEach
        <5>6. MapOption(Some(e.result), h.f) = Some(h.f[e.result]) BY <2>2, <5>1, SomeType, MapOptionType
        <5>7. QED BY <5>2, <5>4, <5>5, <5>6
      <4>4. CASE e.ok = FALSE
        <5>1. f[o.value] = e BY <2>3, <4>1, <4>4
        <5>2. Run(c, o) = e /\ Run(g, o) = e BY <4>2, <4>4, <5>1 DEF MapExit
        <5>3. QED BY <4>4, <5>2, InOrderEach
      <4>5. QED BY <4>1, <4>3, <4>4, ExitCases
    <3>3. QED BY <3>1, <3>2, OptionCases
  <2>6. QED BY <2>1, <2>4, <2>5
<1>9. CASE g.kind = "effect" /\ h.kind = "effect"
  <2> DEFINE F(w) == h.f[w]
             f == [v \in Value |-> FlatMap(g.f[v], F)]
             c == [kind |-> "effect", f |-> f]
  <2>1. Compose(g, h) = c BY <1>9 DEF Compose
  <2>2. g.f \in [Value -> Exits(Value)] /\ h.f \in [Value -> Exits(Value)] BY <1>9, GetterCases
  <2>3. ASSUME NEW v \in Value
        PROVE /\ FlatMap(g.f[v], F) \in Exits(Value)
              /\ g.f[v].ok = TRUE => FlatMap(g.f[v], F) = h.f[g.f[v].result] /\ g.f[v].result \in Value
              /\ g.f[v].ok = FALSE => FlatMap(g.f[v], F) = g.f[v]
    <3>1. g.f[v] \in Exits(Value) BY <2>2
    <3>2. CASE g.f[v].ok = TRUE BY <2>2, <3>1, <3>2, ExitCases DEF FlatMap
    <3>3. CASE g.f[v].ok = FALSE BY <3>1, <3>3 DEF FlatMap
    <3>4. QED BY <3>1, <3>2, <3>3, ExitCases
  <2>4. c \in Getter BY <2>3 DEF Getter, TransformEffect
  <2>5. ASSUME NEW o \in Option PROVE Run(c, o) = InOrder(g, h, o)
    <3>1. CASE o.kind = "none"
      <4>1. Run(c, o) = Ok(None) /\ Run(g, o) = Ok(None) BY <1>9, <3>1, RunEach
      <4>2. InOrder(g, h, o) = Run(h, None) BY <4>1, InOrderEach DEF Ok
      <4>3. Run(h, None) = Ok(None) BY <1>9, RunEach, NoneType
      <4>4. QED BY <4>1, <4>2, <4>3
    <3>2. CASE o.kind = "some"
      <4> DEFINE e == g.f[o.value]
      <4>1. o.value \in Value /\ e \in Exits(Value) BY <2>2, <3>2, OptionCases
      <4>2. Run(c, o) = MapExit(f[o.value], Some) /\ Run(g, o) = MapExit(e, Some) BY <1>9, <3>2, RunEach
      <4>3. CASE e.ok = TRUE
        <5>1. f[o.value] = h.f[e.result] /\ e.result \in Value BY <2>3, <4>1, <4>3
        <5>2. Run(g, o) = Ok(Some(e.result)) BY <4>2, <4>3 DEF MapExit
        <5>3. InOrder(g, h, o) = Run(h, Some(e.result)) BY <5>2, InOrderEach DEF Ok
        <5>4. Run(h, Some(e.result)) = MapExit(h.f[e.result], Some) BY <1>9, <5>1, RunEach, SomeType
        <5>5. QED BY <4>2, <5>1, <5>3, <5>4
      <4>4. CASE e.ok = FALSE
        <5>1. f[o.value] = e BY <2>3, <4>1, <4>4
        <5>2. Run(c, o) = e /\ Run(g, o) = e BY <4>2, <4>4, <5>1 DEF MapExit
        <5>3. QED BY <4>4, <5>2, InOrderEach
      <4>5. QED BY <4>1, <4>3, <4>4, ExitCases
    <3>3. QED BY <3>1, <3>2, OptionCases
  <2>6. QED BY <2>1, <2>4, <2>5
<1>10. CASE \/ g.kind = "transform" /\ h.kind = "optionalEffect"
            \/ g.kind = "optional" /\ h.kind \in {"effect", "optionalEffect"}
            \/ g.kind = "effect" /\ h.kind \in {"optional", "optionalEffect"}
            \/ g.kind = "optionalEffect" /\ h.kind # "passthrough"
  <2>1. Compose(g, h) = Slow(g, h) BY <1>10 DEF Compose
  <2>2. QED BY <2>1, SlowIsRight
<1>11. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, GetterCases

(* Running in order is associative, whatever the getters are. *)
LEMMA OrderTwice ==
  ASSUME NEW g \in Getter, NEW h \in Getter, NEW k \in Getter, NEW o \in Option,
         NEW c \in Getter, \A p \in Option : Run(c, p) = InOrder(g, h, p),
         NEW d \in Getter, \A p \in Option : Run(d, p) = InOrder(h, k, p)
  PROVE  InOrder(c, k, o) = InOrder(g, d, o)
<1>1. Run(g, o) \in Exits(Option) BY RunType
<1>2. CASE Run(g, o).ok = FALSE
  <2>1. Run(c, o) = Run(g, o) BY <1>2, InOrderEach
  <2>2. QED BY <1>2, <2>1, InOrderEach
<1>3. CASE Run(g, o).ok = TRUE
  <2>1. PICK p \in Option : p = Run(g, o).result BY <1>1, <1>3, ExitCases
  <2>2. Run(c, o) = Run(h, p) BY <1>3, <2>1, InOrderEach
  <2>3. InOrder(g, d, o) = InOrder(h, k, p) BY <1>3, <2>1, InOrderEach
  <2>4. Run(h, p) \in Exits(Option) BY RunType
  <2>5. CASE Run(h, p).ok = FALSE BY <2>2, <2>3, <2>5, InOrderEach
  <2>6. CASE Run(h, p).ok = TRUE BY <2>2, <2>3, <2>6, InOrderEach
  <2>7. QED BY <2>4, <2>5, <2>6, ExitCases
<1>4. QED BY <1>1, <1>2, <1>3, ExitCases

THEOREM Associative == ComposeIsAssociative
<1> SUFFICES ASSUME NEW g \in Getter, NEW h \in Getter, NEW k \in Getter, NEW o \in Option
             PROVE  Run(Compose(Compose(g, h), k), o) = Run(Compose(g, Compose(h, k)), o)
    BY DEF ComposeIsAssociative
<1>1. /\ Compose(g, h) \in Getter /\ \A p \in Option : Run(Compose(g, h), p) = InOrder(g, h, p)
      /\ Compose(h, k) \in Getter /\ \A p \in Option : Run(Compose(h, k), p) = InOrder(h, k, p)
  BY Order DEF ComposeRunsInOrder
<1>2. Run(Compose(Compose(g, h), k), o) = InOrder(Compose(g, h), k, o) BY <1>1, Order DEF ComposeRunsInOrder
<1>3. Run(Compose(g, Compose(h, k)), o) = InOrder(g, Compose(h, k), o) BY <1>1, Order DEF ComposeRunsInOrder
<1>4. QED BY <1>1, <1>2, <1>3, OrderTwice

THEOREM Flips == FlipReverses
BY DEF FlipReverses, Flip, ComposeTransformation, Transformation

THEOREM RoundTrips == RoundTripsCompose
<1> SUFFICES ASSUME NEW s \in Transformation, NEW t \in Transformation, NEW o \in Option, BringsBack(t, o),
                    \A p \in Option : Run(t.encode, o) = Ok(p) => BringsBack(s, p)
             PROVE  BringsBack(ComposeTransformation(s, t), o)
    BY DEF RoundTripsCompose
<1> DEFINE enc == Compose(t.encode, s.encode)
           dec == Compose(s.decode, t.decode)
<1>1. s.decode \in Getter /\ s.encode \in Getter /\ t.decode \in Getter /\ t.encode \in Getter BY DEF Transformation
<1>2. /\ enc \in Getter /\ \A p \in Option : Run(enc, p) = InOrder(t.encode, s.encode, p)
      /\ dec \in Getter /\ \A p \in Option : Run(dec, p) = InOrder(s.decode, t.decode, p)
  BY <1>1, Order DEF ComposeRunsInOrder
<1>3. ComposeTransformation(s, t).encode = enc /\ ComposeTransformation(s, t).decode = dec BY DEF ComposeTransformation
<1> HIDE DEF enc, dec
<1>4. Ok(o).ok = TRUE /\ Ok(o).result = o BY DEF Ok
<1>5. Run(t.encode, o) \in Exits(Option) BY <1>1, RunType
<1>6. Run(t.encode, o).ok = TRUE BY <1>1, <1>4, <1>5, InOrderEach, ExitCases DEF BringsBack
<1>7. PICK p \in Option : p = Run(t.encode, o).result /\ Run(t.encode, o) = Ok(p) BY <1>5, <1>6, ExitCases
<1>8. InOrder(s.encode, s.decode, p) = Ok(p) BY <1>7 DEF BringsBack
<1>9. Ok(p).ok = TRUE /\ Ok(p).result = p BY DEF Ok
<1>10. Run(s.encode, p) \in Exits(Option) BY <1>1, RunType
<1>11. Run(s.encode, p).ok = TRUE BY <1>1, <1>8, <1>9, <1>10, InOrderEach, ExitCases
<1>12. PICK q \in Option : q = Run(s.encode, p).result BY <1>10, <1>11, ExitCases
<1>13. Run(enc, o) = Run(s.encode, p) BY <1>1, <1>2, <1>6, <1>7, InOrderEach
<1>14. InOrder(enc, dec, o) = Run(dec, q) BY <1>2, <1>11, <1>12, <1>13, InOrderEach
<1>15. Run(s.decode, q) = Ok(p) BY <1>1, <1>8, <1>11, <1>12, InOrderEach
<1>16. Run(dec, q) = Run(t.decode, p) BY <1>1, <1>2, <1>9, <1>15, InOrderEach
<1>17. Run(t.decode, p) = Ok(o) BY <1>1, <1>6, <1>7, InOrderEach DEF BringsBack
<1>18. QED BY <1>3, <1>14, <1>16, <1>17 DEF BringsBack
=============================================================================
