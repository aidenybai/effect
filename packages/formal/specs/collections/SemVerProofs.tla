---------------------------- MODULE SemVerProofs ----------------------------
EXTENDS SemVer, SequenceTheorems, DictionaryProofs

THEOREM CodesAreOrdered == IsStrictOrder(CodeOrder, Int)
<1>1. \A a, b \in Int : <<a, b>> \in CodeOrder <=> a < b
  BY DEF CodeOrder
<1>2. CodeOrder \subseteq Int \X Int
  BY DEF CodeOrder
<1> QED BY <1>1, <1>2 DEF IsStrictOrder

THEOREM IdentifiersAreWords == Identifiers \subseteq Seq(Int)
<1>1. ASSUME NEW n \in Nat PROVE <<0, n>> \in Seq(Int)
  OBVIOUS
<1>2. ASSUME NEW word \in Seq(Nat) PROVE word \in Seq(Int)
  <2>1. Len(word) \in Nat /\ word \in [1..Len(word) -> Nat]
    OBVIOUS
  <2>2. word \in [1..Len(word) -> Int]
    BY <2>1
  <2> QED BY <2>1, <2>2, SeqDef
<1> QED BY <1>1, <1>2 DEF Identifiers

THEOREM IdentifiersAreOrdered == IsStrictOrder(IdentifierOrder, Identifiers)
<1>1. \A a, b \in Identifiers : <<a, b>> \in IdentifierOrder <=> Before(CodeOrder, a, b)
  BY DEF IdentifierOrder
<1>2. IdentifierOrder \subseteq Identifiers \X Identifiers
  BY DEF IdentifierOrder
<1>3. \A a \in Identifiers : ~Before(CodeOrder, a, a)
  BY CodesAreOrdered, IdentifiersAreWords, Irreflexive
<1>4. ASSUME NEW a \in Identifiers, NEW b \in Identifiers, NEW c \in Identifiers,
             Before(CodeOrder, a, b), Before(CodeOrder, b, c)
      PROVE  Before(CodeOrder, a, c)
  <2>1. a \in Seq(Int) /\ b \in Seq(Int) /\ c \in Seq(Int)
    BY IdentifiersAreWords
  <2> QED BY <1>4, <2>1, CodesAreOrdered, Transitive
<1>5. ASSUME NEW a \in Identifiers, NEW b \in Identifiers
      PROVE  a = b \/ Before(CodeOrder, a, b) \/ Before(CodeOrder, b, a)
  <2>1. a \in Seq(Int) /\ b \in Seq(Int)
    BY IdentifiersAreWords
  <2> QED BY <2>1, CodesAreOrdered, Total
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF IsStrictOrder

(***************************************************************************)
(* Precedence is a strict total order.                                     *)
(***************************************************************************)
THEOREM CoresAreOrdered ==
  /\ \A a \in Cores : ~CoreLess(a, a)
  /\ \A a, b, c \in Cores : CoreLess(a, b) /\ CoreLess(b, c) => CoreLess(a, c)
  /\ \A a, b \in Cores : a = b \/ CoreLess(a, b) \/ CoreLess(b, a)
BY DEF Cores, CoreLess

THEOREM PrereleasesAreOrdered ==
  /\ \A p \in Seq(Identifiers) : ~PrereleaseLess(p, p)
  /\ \A p, q, r \in Seq(Identifiers) : PrereleaseLess(p, q) /\ PrereleaseLess(q, r) => PrereleaseLess(p, r)
  /\ \A p, q \in Seq(Identifiers) : p = q \/ PrereleaseLess(p, q) \/ PrereleaseLess(q, p)
<1>1. \A p \in Seq(Identifiers) : ~PrereleaseLess(p, p)
  BY IdentifiersAreOrdered, Irreflexive DEF PrereleaseLess
<1>2. ASSUME NEW p \in Seq(Identifiers), NEW q \in Seq(Identifiers), NEW r \in Seq(Identifiers),
             PrereleaseLess(p, q), PrereleaseLess(q, r)
      PROVE  PrereleaseLess(p, r)
  <2>1. CASE r = <<>>
    BY <1>2, <2>1 DEF PrereleaseLess
  <2>2. CASE r # <<>>
    <3>1. Before(IdentifierOrder, p, q) /\ Before(IdentifierOrder, q, r)
      BY <1>2, <2>2 DEF PrereleaseLess
    <3>2. Before(IdentifierOrder, p, r)
      BY <3>1, IdentifiersAreOrdered, Transitive
    <3> QED BY <1>2, <3>2 DEF PrereleaseLess
  <2> QED BY <2>1, <2>2
<1>3. ASSUME NEW p \in Seq(Identifiers), NEW q \in Seq(Identifiers)
      PROVE  p = q \/ PrereleaseLess(p, q) \/ PrereleaseLess(q, p)
  <2>1. p = q \/ Before(IdentifierOrder, p, q) \/ Before(IdentifierOrder, q, p)
    BY IdentifiersAreOrdered, Total
  <2> QED BY <2>1 DEF PrereleaseLess
<1> QED BY <1>1, <1>2, <1>3

THEOREM PrecedenceIsIrreflexive == \A a \in Versions : ~Precedes(a, a)
<1> SUFFICES ASSUME NEW a \in Versions PROVE ~Precedes(a, a)
  OBVIOUS
<1>1. a.core \in Cores /\ a.pre \in Seq(Identifiers)
  BY DEF Versions
<1> QED BY <1>1, CoresAreOrdered, PrereleasesAreOrdered DEF Precedes

THEOREM PrecedenceIsTransitive ==
  ASSUME NEW a \in Versions, NEW b \in Versions, NEW c \in Versions, Precedes(a, b), Precedes(b, c)
  PROVE  Precedes(a, c)
<1>1. /\ a.core \in Cores /\ a.pre \in Seq(Identifiers)
      /\ b.core \in Cores /\ b.pre \in Seq(Identifiers)
      /\ c.core \in Cores /\ c.pre \in Seq(Identifiers)
  BY DEF Versions
<1>2. CASE CoreLess(a.core, b.core) /\ CoreLess(b.core, c.core)
  BY <1>1, <1>2, CoresAreOrdered DEF Precedes
<1>3. CASE CoreLess(a.core, b.core) /\ b.core = c.core
  BY <1>3 DEF Precedes
<1>4. CASE a.core = b.core /\ CoreLess(b.core, c.core)
  BY <1>4 DEF Precedes
<1>5. CASE a.core = b.core /\ b.core = c.core /\ PrereleaseLess(a.pre, b.pre) /\ PrereleaseLess(b.pre, c.pre)
  <2>1. PrereleaseLess(a.pre, c.pre)
    BY <1>1, <1>5, PrereleasesAreOrdered
  <2> QED BY <1>5, <2>1 DEF Precedes
<1> QED BY <1>2, <1>3, <1>4, <1>5 DEF Precedes

THEOREM PrecedenceIsTotal ==
  ASSUME NEW a \in Versions, NEW b \in Versions
  PROVE  a = b \/ Precedes(a, b) \/ Precedes(b, a)
<1>1. a.core \in Cores /\ a.pre \in Seq(Identifiers) /\ b.core \in Cores /\ b.pre \in Seq(Identifiers)
  BY DEF Versions
<1>2. a.core = b.core \/ CoreLess(a.core, b.core) \/ CoreLess(b.core, a.core)
  BY <1>1, CoresAreOrdered
<1>3. a.pre = b.pre \/ PrereleaseLess(a.pre, b.pre) \/ PrereleaseLess(b.pre, a.pre)
  BY <1>1, PrereleasesAreOrdered
<1>4. a.core = b.core /\ a.pre = b.pre => a = b
  BY DEF Versions
<1> QED BY <1>2, <1>3, <1>4 DEF Precedes

(***************************************************************************)
(* X.Y.Z-0 comes before every other version with that core.                *)
(***************************************************************************)
THEOREM FirstIsLeast ==
  /\ First \in Seq(Identifiers)
  /\ \A p \in Seq(Identifiers) : ~PrereleaseLess(p, First)
<1>1. <<0, 0>> \in Identifiers
  BY DEF Identifiers
<1>2. First \in Seq(Identifiers) /\ Len(First) = 1 /\ First[1] = <<0, 0>>
  BY <1>1 DEF First
<1>3. ASSUME NEW id \in Identifiers, <<id, <<0, 0>>>> \in IdentifierOrder PROVE FALSE
  <2>1. PICK n \in Nat \ {0} : BeforeAt(CodeOrder, id, <<0, 0>>, n)
    BY <1>1, <1>3 DEF IdentifierOrder, Before
  <2>2. n \in {1, 2} /\ Len(id) \in Nat /\ Len(id) >= 2
    BY <2>1 DEF BeforeAt, Identifiers
  <2>3. <<id[n], 0>> \in CodeOrder
    BY <2>1, <2>2 DEF BeforeAt
  <2>4. id[n] \in Nat
    BY <2>2 DEF Identifiers
  <2> QED BY <2>3, <2>4 DEF CodeOrder
<1>4. ASSUME NEW p \in Seq(Identifiers), PrereleaseLess(p, First) PROVE FALSE
  <2>1. p # <<>> /\ Before(IdentifierOrder, p, First)
    BY <1>2, <1>4 DEF PrereleaseLess
  <2>2. PICK n \in Nat \ {0} : BeforeAt(IdentifierOrder, p, First, n)
    BY <2>1 DEF Before
  <2>3. n = 1 /\ 1 \in 1..Len(p)
    BY <1>2, <2>1, <2>2 DEF BeforeAt
  <2>4. <<p[1], <<0, 0>>>> \in IdentifierOrder
    BY <1>2, <2>2, <2>3 DEF BeforeAt
  <2>5. p[1] \in Identifiers
    BY <2>3
  <2> QED BY <1>3, <2>4, <2>5
<1> QED BY <1>2, <1>4

THEOREM BelowFirst ==
  ASSUME NEW version \in Versions, NEW major \in Nat, NEW minor \in Nat, NEW patch \in Nat
  PROVE  /\ Precedes(version, Version(major, minor, patch, First)) <=> CoreLess(version.core, <<major, minor, patch>>)
         /\ version.pre = <<>> =>
              (Precedes(version, Version(major, minor, patch, <<>>)) <=> CoreLess(version.core, <<major, minor, patch>>))
<1>1. version.pre \in Seq(Identifiers)
  BY DEF Versions
<1>2. ~PrereleaseLess(version.pre, First)
  BY <1>1, FirstIsLeast
<1>3. version.pre = <<>> => ~PrereleaseLess(version.pre, <<>>)
  BY DEF PrereleaseLess
<1> QED BY <1>2, <1>3 DEF Precedes, Version

THEOREM Bounds ==
  ASSUME NEW version \in Versions, NEW major \in Nat, NEW minor \in Nat
  PROVE  /\ SpansMajor(version, major)
         /\ SpansMinor(version, major, minor)
         /\ SpansMajorReleases(version, major)
         /\ SpansMinorReleases(version, major, minor)
<1>1. version.core[1] \in Nat /\ version.core[2] \in Nat /\ version.core[3] \in Nat
  BY DEF Versions, Cores
<1>2. ~CoreLess(version.core, <<major, 0, 0>>) /\ CoreLess(version.core, <<major + 1, 0, 0>>) <=> version.core[1] = major
  BY <1>1 DEF CoreLess
<1>3. ~CoreLess(version.core, <<major, minor, 0>>) /\ CoreLess(version.core, <<major, minor + 1, 0>>)
        <=> version.core[1] = major /\ version.core[2] = minor
  BY <1>1 DEF CoreLess
<1>4. major + 1 \in Nat /\ minor + 1 \in Nat /\ 0 \in Nat
  OBVIOUS
<1>5. SpansMajor(version, major) /\ SpansMajorReleases(version, major)
  BY <1>2, <1>4, BelowFirst DEF SpansMajor, SpansMajorReleases, Within
<1>6. SpansMinor(version, major, minor) /\ SpansMinorReleases(version, major, minor)
  BY <1>3, <1>4, BelowFirst DEF SpansMinor, SpansMinorReleases, Within
<1> QED BY <1>5, <1>6

THEOREM PatchBounds ==
  ASSUME NEW version \in Versions, NEW low \in Versions
  PROVE  SpansPatch(version, low)
<1> DEFINE a == low.core[1]
           b == low.core[2]
           c == low.core[3]
<1>1. version.core \in Cores /\ low.core \in Cores
  BY DEF Versions
<1>2. a \in Nat /\ b \in Nat /\ c \in Nat /\ low.core = <<a, b, c>>
  BY <1>1 DEF Cores
<1>3. Precedes(version, Version(a, b, c + 1, First)) <=> CoreLess(version.core, <<a, b, c + 1>>)
  BY <1>2, BelowFirst
<1>4. CoreLess(version.core, <<a, b, c + 1>>) <=> version.core = low.core \/ CoreLess(version.core, low.core)
  BY <1>1, <1>2 DEF CoreLess, Cores
<1>5. CoreLess(version.core, low.core) => Precedes(version, low)
  BY DEF Precedes
<1>6. version.core = low.core => ~CoreLess(version.core, low.core)
  BY <1>1, CoresAreOrdered
<1> HIDE DEF a, b, c
<1>7. Within(version, low, Version(a, b, c + 1, First)) <=> version.core = low.core /\ ~Precedes(version, low)
  BY <1>3, <1>4, <1>5 DEF Within
<1> QED BY <1>7 DEF SpansPatch, a, b, c

(***************************************************************************)
(* What TLC checks holds for all versions.                                 *)
(***************************************************************************)
THEOREM TypeCorrect == Spec => []TypeOK
<1>1. Init => TypeOK
  BY SamplesAreVersions DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  BY DEF TypeOK, Next, vars
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => []Ordered /\ []Desugared
<1>1. TypeOK => Ordered
  <2> SUFFICES ASSUME TypeOK PROVE Ordered
    OBVIOUS
  <2>1. u \in Versions /\ v \in Versions /\ w \in Versions
    BY DEF TypeOK
  <2>2. Precedes(u, v) /\ Precedes(v, w) => Precedes(u, w)
    BY <2>1, PrecedenceIsTransitive
  <2> QED BY <2>1, <2>2, PrecedenceIsIrreflexive, PrecedenceIsTotal DEF Ordered
<1>2. TypeOK => Desugared
  <2> SUFFICES ASSUME TypeOK PROVE Desugared
    OBVIOUS
  <2>1. u \in Versions /\ v \in Versions /\ v.core[1] \in Nat /\ v.core[2] \in Nat
    BY DEF TypeOK, Versions, Cores
  <2> QED BY <2>1, Bounds, PatchBounds DEF Desugared
<1> QED BY <1>1, <1>2, TypeCorrect, PTL
=============================================================================
