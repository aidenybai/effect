----------------------------- MODULE OpticProofs -----------------------------
EXTENDS Optic, TLAPS

LEMMA ResultCases == ASSUME NEW X, NEW r \in Result(X)
                     PROVE r = <<>> \/ \E x \in X : r = <<x>> /\ r[1] = x /\ r # <<>>
BY DEF Result

LEMMA ResultValue == ASSUME NEW X, NEW x \in X
                     PROVE <<x>> \in Result(X) /\ <<x>> # <<>> /\ <<x>>[1] = x
BY DEF Result

LEMMA ResultSame == ASSUME NEW x, NEW y, <<x>> = <<y>> PROVE x = y
<1>1. <<x>>[1] = <<y>>[1] OBVIOUS
<1>2. QED BY <1>1

THEOREM IsosCompose ==
  ASSUME NEW S, NEW A, NEW B, NEW o \in Isos(S, A), NEW p \in Isos(A, B),
         LawfulIso(o, S, A), LawfulIso(p, A, B)
  PROVE  LET c == ComposeIso(o, p, S, A, B) IN c \in Isos(S, B) /\ LawfulIso(c, S, B)
BY DEF Isos, LawfulIso, ComposeIso

THEOREM LensesCompose ==
  ASSUME NEW S, NEW A, NEW B, NEW o \in Lenses(S, A), NEW p \in Lenses(A, B),
         LawfulLens(o, S, A), LawfulLens(p, A, B)
  PROVE  LET c == ComposeLens(o, p, S, A, B) IN c \in Lenses(S, B) /\ LawfulLens(c, S, B)
<1> DEFINE c == ComposeLens(o, p, S, A, B)
<1> USE DEF Lenses
<1>1. ASSUME NEW b \in B, NEW s \in S
      PROVE  /\ o.get[s] \in A
             /\ p.replace[<<b, o.get[s]>>] \in A
             /\ c.replace[<<b, s>>] = o.replace[<<p.replace[<<b, o.get[s]>>], s>>]
             /\ c.replace[<<b, s>>] \in S
             /\ o.get[c.replace[<<b, s>>]] = p.replace[<<b, o.get[s]>>]
  BY DEF ComposeLens, LawfulLens
<1>2. \A s \in S : c.get[s] = p.get[o.get[s]] /\ c.get[s] \in B
  BY DEF ComposeLens
<1>3. c \in Lenses(S, B)
  <2>1. \A x \in B \X S : o.replace[<<p.replace[<<x[1], o.get[x[2]]>>], x[2]>>] \in S
    OBVIOUS
  <2>2. QED BY <2>1 DEF ComposeLens
<1>4. \A b \in B, s \in S : c.get[c.replace[<<b, s>>]] = b
  BY <1>1, <1>2 DEF LawfulLens
<1>5. \A s \in S : c.replace[<<c.get[s], s>>] = s
  BY <1>1, <1>2 DEF LawfulLens
<1>6. ASSUME NEW a \in B, NEW b \in B, NEW s \in S
      PROVE  c.replace[<<b, c.replace[<<a, s>>]>>] = c.replace[<<b, s>>]
  <2> DEFINE t == c.replace[<<a, s>>]
  <2>1. t \in S /\ o.get[t] = p.replace[<<a, o.get[s]>>] /\ o.get[s] \in A BY <1>1
  <2>2. p.replace[<<b, o.get[t]>>] = p.replace[<<b, o.get[s]>>] BY <2>1 DEF LawfulLens
  <2>3. c.replace[<<b, t>>] = o.replace[<<p.replace[<<b, o.get[s]>>], t>>] BY <1>1, <2>1, <2>2
  <2>4. t = o.replace[<<p.replace[<<a, o.get[s]>>], s>>] BY <1>1
  <2>5. p.replace[<<a, o.get[s]>>] \in A /\ p.replace[<<b, o.get[s]>>] \in A BY <1>1
  <2>6. o.replace[<<p.replace[<<b, o.get[s]>>], t>>] = o.replace[<<p.replace[<<b, o.get[s]>>], s>>]
    BY <2>4, <2>5 DEF LawfulLens
  <2>7. QED BY <1>1, <2>3, <2>6
<1>7. QED BY <1>3, <1>4, <1>5, <1>6 DEF LawfulLens

THEOREM PrismsCompose ==
  ASSUME NEW S, NEW A, NEW B, NEW o \in Prisms(S, A), NEW p \in Prisms(A, B),
         LawfulPrism(o, S, A), LawfulPrism(p, A, B)
  PROVE  LET c == ComposePrism(o, p, S, A, B) IN c \in Prisms(S, B) /\ LawfulPrism(c, S, B)
<1> DEFINE c == ComposePrism(o, p, S, A, B)
<1> USE DEF Prisms
<1>1. ASSUME NEW s \in S
      PROVE  \/ o.get[s] = <<>> /\ c.get[s] = <<>>
             \/ \E a \in A : o.get[s] = <<a>> /\ c.get[s] = p.get[a]
  BY ResultCases DEF ComposePrism
<1>2. \A s \in S : c.get[s] \in Result(B) BY <1>1 DEF Result
<1>3. c \in Prisms(S, B)
  <2>1. c.get \in [S -> Result(B)] BY <1>2 DEF ComposePrism
  <2>2. c.set \in [B -> S] BY DEF ComposePrism
  <2>3. c = [get |-> c.get, set |-> c.set] BY DEF ComposePrism
  <2>4. QED BY <2>1, <2>2, <2>3
<1>4. ASSUME NEW b \in B PROVE c.get[c.set[b]] = <<b>>
  <2>1. p.set[b] \in A /\ c.set[b] = o.set[p.set[b]] /\ c.set[b] \in S BY DEF ComposePrism
  <2>2. o.get[c.set[b]] = <<p.set[b]>> BY <2>1 DEF LawfulPrism
  <2>3. c.get[c.set[b]] = p.get[p.set[b]] BY <1>1, <2>1, <2>2, ResultSame, ResultValue
  <2>4. QED BY <2>3 DEF LawfulPrism
<1>5. ASSUME NEW b \in B, NEW s \in S, c.get[s] = <<b>> PROVE c.set[b] = s
  <2>1. PICK a \in A : o.get[s] = <<a>> /\ p.get[a] = <<b>> BY <1>1, <1>5, ResultValue
  <2>2. p.set[b] = a /\ o.set[a] = s BY <2>1 DEF LawfulPrism
  <2>3. QED BY <2>2 DEF ComposePrism
<1>6. QED BY <1>3, <1>4, <1>5 DEF LawfulPrism

LEMMA OptionalGet ==
  ASSUME NEW S, NEW A, NEW B, NEW o \in Optionals(S, A), NEW p \in Optionals(A, B), NEW s \in S
  PROVE  LET c == ComposeOptional(o, p, S, A, B)
         IN  \/ o.get[s] = <<>> /\ c.get[s] = <<>>
             \/ \E a \in A : o.get[s] = <<a>> /\ c.get[s] = p.get[a]
<1>1. o.get[s] \in Result(A) BY DEF Optionals
<1>2. QED BY <1>1, ResultCases DEF ComposeOptional

LEMMA OptionalReplace ==
  ASSUME NEW S, NEW A, NEW B, NEW o \in Optionals(S, A), NEW p \in Optionals(A, B), NEW s \in S, NEW b \in B
  PROVE  LET c == ComposeOptional(o, p, S, A, B)
         IN  \/ o.get[s] = <<>> /\ c.replace[<<b, s>>] = <<>>
             \/ \E a \in A : /\ o.get[s] = <<a>>
                             /\ \/ p.replace[<<b, a>>] = <<>> /\ c.replace[<<b, s>>] = <<>>
                                \/ \E x \in A : /\ p.replace[<<b, a>>] = <<x>>
                                                /\ c.replace[<<b, s>>] = o.replace[<<x, s>>]
<1> DEFINE c == ComposeOptional(o, p, S, A, B)
<1>1. o.get[s] \in Result(A) BY DEF Optionals
<1>2. c.replace[<<b, s>>] = ReplaceThrough(o, p, b, s) BY DEF ComposeOptional
<1>3. CASE o.get[s] = <<>> BY <1>2, <1>3 DEF ReplaceThrough
<1>4. ASSUME NEW a \in A, o.get[s] = <<a>>, o.get[s][1] = a, o.get[s] # <<>>
      PROVE  \/ p.replace[<<b, a>>] = <<>> /\ c.replace[<<b, s>>] = <<>>
             \/ \E x \in A : p.replace[<<b, a>>] = <<x>> /\ c.replace[<<b, s>>] = o.replace[<<x, s>>]
  <2>1. p.replace[<<b, a>>] \in Result(A) BY DEF Optionals
  <2>2. CASE p.replace[<<b, a>>] = <<>> BY <1>2, <1>4, <2>2 DEF ReplaceThrough
  <2>3. ASSUME NEW x \in A, p.replace[<<b, a>>] = <<x>>, p.replace[<<b, a>>][1] = x, p.replace[<<b, a>>] # <<>>
        PROVE  c.replace[<<b, s>>] = o.replace[<<x, s>>]
    BY <1>2, <1>4, <2>3 DEF ReplaceThrough
  <2>4. QED BY <2>1, <2>2, <2>3, ResultCases
<1>5. QED BY <1>1, <1>3, <1>4, ResultCases

LEMMA OptionalType ==
  ASSUME NEW S, NEW A, NEW B, NEW o \in Optionals(S, A), NEW p \in Optionals(A, B)
  PROVE  ComposeOptional(o, p, S, A, B) \in Optionals(S, B)
<1> DEFINE c == ComposeOptional(o, p, S, A, B)
<1>1. \A s \in S : c.get[s] \in Result(B)
  <2> TAKE s \in S
  <2>1. <<>> \in Result(B) /\ \A a \in A : p.get[a] \in Result(B) BY DEF Result, Optionals
  <2>2. QED BY <2>1, OptionalGet
<1>2. \A b \in B, s \in S : c.replace[<<b, s>>] \in Result(S)
  <2> TAKE b \in B, s \in S
  <2>1. <<>> \in Result(S) /\ \A x \in A : o.replace[<<x, s>>] \in Result(S) BY DEF Result, Optionals
  <2>2. QED BY <2>1, OptionalReplace
<1>3. c.get \in [S -> Result(B)] BY <1>1 DEF ComposeOptional
<1>4. c.replace \in [B \X S -> Result(S)]
  <2>1. c.replace = [x \in B \X S |-> c.replace[x]] BY DEF ComposeOptional
  <2>2. \A x \in B \X S : c.replace[x] \in Result(S) BY <1>2
  <2>3. QED BY <2>1, <2>2
<1>5. c = [get |-> c.get, replace |-> c.replace] BY DEF ComposeOptional
<1>6. QED BY <1>3, <1>4, <1>5 DEF Optionals

THEOREM OptionalsCompose ==
  ASSUME NEW S, NEW A, NEW B, NEW o \in Optionals(S, A), NEW p \in Optionals(A, B),
         LawfulOptional(o, S, A), LawfulOptional(p, A, B)
  PROVE  LawfulOptional(ComposeOptional(o, p, S, A, B), S, B)
<1> DEFINE c == ComposeOptional(o, p, S, A, B)
<1>1. ASSUME NEW b \in B, NEW s \in S, NEW t \in S, c.replace[<<b, s>>] = <<t>>
      PROVE  \E a, x \in A : /\ o.get[s] = <<a>> /\ p.replace[<<b, a>>] = <<x>>
                             /\ o.replace[<<x, s>>] = <<t>> /\ o.get[t] = <<x>>
  <2>1. PICK a \in A, x \in A : o.get[s] = <<a>> /\ p.replace[<<b, a>>] = <<x>> /\ o.replace[<<x, s>>] = <<t>>
    BY <1>1, OptionalReplace, ResultValue
  <2>2. o.get[t] = <<x>> BY <2>1 DEF LawfulOptional
  <2>3. QED BY <2>1, <2>2
<1>2. ASSUME NEW b \in B, NEW s \in S, NEW t \in S, c.replace[<<b, s>>] = <<t>> PROVE c.get[t] = <<b>>
  <2>1. PICK a, x \in A : p.replace[<<b, a>>] = <<x>> /\ o.get[t] = <<x>> BY <1>1, <1>2
  <2>2. p.get[x] = <<b>> BY <2>1 DEF LawfulOptional
  <2>3. c.get[t] = p.get[x] BY <2>1, OptionalGet, ResultValue, ResultSame
  <2>4. QED BY <2>2, <2>3
<1>3. ASSUME NEW b \in B, NEW s \in S, c.get[s] = <<b>> PROVE c.replace[<<b, s>>] = <<s>>
  <2>1. PICK a \in A : o.get[s] = <<a>> /\ p.get[a] = <<b>> BY <1>3, OptionalGet, ResultValue
  <2>2. p.replace[<<b, a>>] = <<a>> /\ o.replace[<<a, s>>] = <<s>> BY <2>1 DEF LawfulOptional
  <2>3. c.replace[<<b, s>>] = o.replace[<<a, s>>] BY <2>1, <2>2, OptionalReplace, ResultValue, ResultSame
  <2>4. QED BY <2>2, <2>3
<1>4. ASSUME NEW b \in B, NEW d \in B, NEW s \in S, NEW t \in S, c.replace[<<b, s>>] = <<t>>
      PROVE  c.replace[<<d, t>>] = c.replace[<<d, s>>]
  <2>1. PICK a, x \in A : /\ o.get[s] = <<a>> /\ p.replace[<<b, a>>] = <<x>>
                          /\ o.replace[<<x, s>>] = <<t>> /\ o.get[t] = <<x>>
    BY <1>1, <1>4
  <2>2. p.replace[<<d, x>>] = p.replace[<<d, a>>] BY <2>1 DEF LawfulOptional
  <2>3. \A y \in A : o.replace[<<y, t>>] = o.replace[<<y, s>>] BY <2>1 DEF LawfulOptional
  <2>4. \/ p.replace[<<d, a>>] = <<>> /\ c.replace[<<d, s>>] = <<>>
        \/ \E y \in A : p.replace[<<d, a>>] = <<y>> /\ c.replace[<<d, s>>] = o.replace[<<y, s>>]
    BY <2>1, OptionalReplace, ResultValue, ResultSame
  <2>5. \/ p.replace[<<d, x>>] = <<>> /\ c.replace[<<d, t>>] = <<>>
        \/ \E y \in A : p.replace[<<d, x>>] = <<y>> /\ c.replace[<<d, t>>] = o.replace[<<y, t>>]
    BY <2>1, OptionalReplace, ResultValue, ResultSame
  <2>6. QED BY <2>2, <2>3, <2>4, <2>5, ResultSame, ResultValue
<1>5. QED BY <1>2, <1>3, <1>4 DEF LawfulOptional

THEOREM LensIsOptional ==
  ASSUME NEW S, NEW A, NEW o \in Lenses(S, A), LawfulLens(o, S, A)
  PROVE  LET c == OfLens(o, S, A) IN c \in Optionals(S, A) /\ LawfulOptional(c, S, A)
<1> DEFINE c == OfLens(o, S, A)
<1>1. \A s \in S : c.get[s] = <<o.get[s]>> /\ o.get[s] \in A BY DEF OfLens, Lenses
<1>2. \A a \in A, s \in S : c.replace[<<a, s>>] = <<o.replace[<<a, s>>]>> /\ o.replace[<<a, s>>] \in S
  BY DEF OfLens, Lenses
<1>3. c \in Optionals(S, A)
  <2>1. \A x \in A \X S : <<o.replace[x]>> \in Result(S) BY DEF Lenses, Result
  <2>2. \A s \in S : <<o.get[s]>> \in Result(A) BY DEF Lenses, Result
  <2>3. QED BY <2>1, <2>2 DEF OfLens, Optionals
<1>4. \A a \in A, s, t \in S : c.replace[<<a, s>>] = <<t>> => t = o.replace[<<a, s>>] BY <1>2, ResultSame
<1>5. \A a \in A, s \in S : c.get[s] = <<a>> => a = o.get[s] BY <1>1, ResultSame
<1>6. QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF LawfulLens, LawfulOptional

THEOREM PrismIsOptional ==
  ASSUME NEW S, NEW A, NEW o \in Prisms(S, A), LawfulPrism(o, S, A)
  PROVE  LET c == OfPrism(o, S, A) IN c \in Optionals(S, A) /\ LawfulOptional(c, S, A)
<1> DEFINE c == OfPrism(o, S, A)
<1>1. \A a \in A, s \in S : c.replace[<<a, s>>] = <<o.set[a]>> /\ o.set[a] \in S BY DEF OfPrism, Prisms
<1>2. c.get = o.get BY DEF OfPrism
<1>3. c \in Optionals(S, A)
  <2>1. \A x \in A \X S : <<o.set[x[1]]>> \in Result(S) BY DEF Prisms, Result
  <2>2. QED BY <2>1 DEF OfPrism, Prisms, Optionals
<1>4. \A a \in A, s, t \in S : c.replace[<<a, s>>] = <<t>> => t = o.set[a] BY <1>1, ResultSame
<1>5. QED BY <1>1, <1>2, <1>3, <1>4 DEF LawfulPrism, LawfulOptional

(* Optic keeps a flat list of steps, which is the same as any nesting of the compositions. *)
THEOREM Associative ==
  ASSUME NEW S, NEW A, NEW B, NEW C,
         NEW o \in Optionals(S, A), NEW p \in Optionals(A, B), NEW q \in Optionals(B, C)
  PROVE  ComposeOptional(ComposeOptional(o, p, S, A, B), q, S, B, C)
           = ComposeOptional(o, ComposeOptional(p, q, A, B, C), S, A, C)
<1> DEFINE op == ComposeOptional(o, p, S, A, B)
           pq == ComposeOptional(p, q, A, B, C)
           left == ComposeOptional(op, q, S, B, C)
           right == ComposeOptional(o, pq, S, A, C)
<1>1. op \in Optionals(S, B) /\ pq \in Optionals(A, C) BY OptionalType
<1>2. ASSUME NEW s \in S PROVE left.get[s] = right.get[s]
  <2>1. CASE o.get[s] = <<>>
    <3>1. op.get[s] = <<>> BY <2>1, OptionalGet, ResultValue
    <3>2. left.get[s] = <<>> BY <1>1, <3>1, OptionalGet, ResultValue
    <3>3. right.get[s] = <<>> BY <1>1, <2>1, OptionalGet, ResultValue
    <3>4. QED BY <3>2, <3>3
  <2>2. ASSUME NEW a \in A, o.get[s] = <<a>> PROVE left.get[s] = right.get[s]
    <3>1. op.get[s] = p.get[a] BY <2>2, OptionalGet, ResultValue, ResultSame
    <3>2. right.get[s] = pq.get[a] BY <1>1, <2>2, OptionalGet, ResultValue, ResultSame
    <3>3. p.get[a] \in Result(B) BY DEF Optionals
    <3>4. CASE p.get[a] = <<>>
      BY <1>1, <3>1, <3>2, <3>4, OptionalGet, ResultValue
    <3>5. ASSUME NEW b \in B, p.get[a] = <<b>> PROVE left.get[s] = right.get[s]
      <4>1. left.get[s] = q.get[b] BY <1>1, <3>1, <3>5, OptionalGet, ResultValue, ResultSame
      <4>2. pq.get[a] = q.get[b] BY <3>5, OptionalGet, ResultValue, ResultSame
      <4>3. QED BY <3>2, <4>1, <4>2
    <3>6. QED BY <3>3, <3>4, <3>5, ResultCases
  <2>3. o.get[s] \in Result(A) BY DEF Optionals
  <2>4. QED BY <2>1, <2>2, <2>3, ResultCases
<1>3. ASSUME NEW d \in C, NEW s \in S PROVE left.replace[<<d, s>>] = right.replace[<<d, s>>]
  <2>1. CASE o.get[s] = <<>>
    <3>1. op.get[s] = <<>> BY <2>1, OptionalGet, ResultValue
    <3>2. left.replace[<<d, s>>] = <<>> BY <1>1, <3>1, OptionalReplace, ResultValue
    <3>3. right.replace[<<d, s>>] = <<>> BY <1>1, <2>1, OptionalReplace, ResultValue
    <3>4. QED BY <3>2, <3>3
  <2>2. ASSUME NEW a \in A, o.get[s] = <<a>> PROVE left.replace[<<d, s>>] = right.replace[<<d, s>>]
    <3>1. op.get[s] = p.get[a] BY <2>2, OptionalGet, ResultValue, ResultSame
    <3>2. \/ pq.replace[<<d, a>>] = <<>> /\ right.replace[<<d, s>>] = <<>>
          \/ \E y \in A : pq.replace[<<d, a>>] = <<y>> /\ right.replace[<<d, s>>] = o.replace[<<y, s>>]
      BY <1>1, <2>2, OptionalReplace, ResultValue, ResultSame
    <3>3. CASE p.get[a] = <<>>
      <4>1. left.replace[<<d, s>>] = <<>> BY <1>1, <3>1, <3>3, OptionalReplace, ResultValue
      <4>2. pq.replace[<<d, a>>] = <<>> BY <3>3, OptionalReplace, ResultValue
      <4>3. QED BY <3>2, <4>1, <4>2, ResultValue
    <3>4. ASSUME NEW b \in B, p.get[a] = <<b>> PROVE left.replace[<<d, s>>] = right.replace[<<d, s>>]
      <4>1. \/ q.replace[<<d, b>>] = <<>> /\ left.replace[<<d, s>>] = <<>>
            \/ \E x \in B : q.replace[<<d, b>>] = <<x>> /\ left.replace[<<d, s>>] = op.replace[<<x, s>>]
        BY <1>1, <3>1, <3>4, OptionalReplace, ResultValue, ResultSame
      <4>2. \/ q.replace[<<d, b>>] = <<>> /\ pq.replace[<<d, a>>] = <<>>
            \/ \E x \in B : q.replace[<<d, b>>] = <<x>> /\ pq.replace[<<d, a>>] = p.replace[<<x, a>>]
        BY <3>4, OptionalReplace, ResultValue, ResultSame
      <4>3. CASE q.replace[<<d, b>>] = <<>> BY <3>2, <4>1, <4>2, <4>3, ResultValue
      <4>4. ASSUME NEW x \in B, q.replace[<<d, b>>] = <<x>>
            PROVE  left.replace[<<d, s>>] = right.replace[<<d, s>>]
        <5>1. left.replace[<<d, s>>] = op.replace[<<x, s>>] BY <4>1, <4>4, ResultValue, ResultSame
        <5>2. pq.replace[<<d, a>>] = p.replace[<<x, a>>] BY <4>2, <4>4, ResultValue, ResultSame
        <5>3. \/ p.replace[<<x, a>>] = <<>> /\ op.replace[<<x, s>>] = <<>>
              \/ \E y \in A : p.replace[<<x, a>>] = <<y>> /\ op.replace[<<x, s>>] = o.replace[<<y, s>>]
          BY <2>2, OptionalReplace, ResultValue, ResultSame
        <5>4. QED BY <3>2, <5>1, <5>2, <5>3, ResultValue, ResultSame
      <4>5. q.replace[<<d, b>>] \in Result(B) BY DEF Optionals
      <4>6. QED BY <4>3, <4>4, <4>5, ResultCases
    <3>5. p.get[a] \in Result(B) BY DEF Optionals
    <3>6. QED BY <3>3, <3>4, <3>5, ResultCases
  <2>3. o.get[s] \in Result(A) BY DEF Optionals
  <2>4. QED BY <2>1, <2>2, <2>3, ResultCases
<1>4. left.get = right.get
  <2>1. left.get = [s \in S |-> left.get[s]] /\ right.get = [s \in S |-> right.get[s]] BY DEF ComposeOptional
  <2>2. QED BY <1>2, <2>1
<1>5. left.replace = right.replace
  <2>1. /\ left.replace = [x \in C \X S |-> left.replace[x]]
        /\ right.replace = [x \in C \X S |-> right.replace[x]]
    BY DEF ComposeOptional
  <2>2. \A x \in C \X S : left.replace[x] = right.replace[x] BY <1>3
  <2>3. QED BY <2>1, <2>2
<1>6. left = [get |-> left.get, replace |-> left.replace] /\ right = [get |-> right.get, replace |-> right.replace]
  BY DEF ComposeOptional
<1>7. QED BY <1>4, <1>5, <1>6
=============================================================================
