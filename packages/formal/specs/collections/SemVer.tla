------------------------------- MODULE SemVer -------------------------------
(***************************************************************************)
(* Precedence of semantic versions, and the bounds that SemVerRange turns  *)
(* a caret, a tilde or a partial version into.                             *)
(*                                                                         *)
(* An identifier is a list of integers: <<0, n>> for the number n, and 1   *)
(* before the character codes of any other one.  So their dictionary order *)
(* puts numbers first, by value, and compares the others in ASCII order.   *)
(***************************************************************************)
EXTENDS Dictionary

CONSTANT Samples

VARIABLES u, v, w

Identifiers == {<<0, n>> : n \in Nat} \cup {word \in Seq(Nat) : Len(word) >= 2 /\ word[1] = 1}

CodeOrder == {pair \in Int \X Int : pair[1] < pair[2]}

IdentifierOrder == {pair \in Identifiers \X Identifiers : Before(CodeOrder, pair[1], pair[2])}

Cores == Nat \X Nat \X Nat

Versions == [core : Cores, pre : Seq(Identifiers)]

ASSUME SamplesAreVersions == Samples \subseteq Versions

CoreLess(a, b) ==
  \/ a[1] < b[1]
  \/ a[1] = b[1] /\ a[2] < b[2]
  \/ a[1] = b[1] /\ a[2] = b[2] /\ a[3] < b[3]

(* A release comes after its prereleases. *)
PrereleaseLess(p, q) == p # <<>> /\ (q = <<>> \/ Before(IdentifierOrder, p, q))

Precedes(a, b) == CoreLess(a.core, b.core) \/ (a.core = b.core /\ PrereleaseLess(a.pre, b.pre))

(***************************************************************************)
(* Ranges.  `<X.Y.Z-0` is meant to exclude X.Y.Z and all its prereleases.  *)
(***************************************************************************)
First == << <<0, 0>> >>

Version(major, minor, patch, pre) == [core |-> <<major, minor, patch>>, pre |-> pre]

Within(version, low, high) == ~Precedes(version, low) /\ Precedes(version, high)

(* 1.x with prereleases is >=1.0.0-0 <2.0.0-0, and 1.2.x is >=1.2.0-0 <1.3.0-0. *)
SpansMajor(version, major) ==
  Within(version, Version(major, 0, 0, First), Version(major + 1, 0, 0, First)) <=> version.core[1] = major

SpansMinor(version, major, minor) ==
  Within(version, Version(major, minor, 0, First), Version(major, minor + 1, 0, First))
    <=> version.core[1] = major /\ version.core[2] = minor

(* Without prereleases the lower bound is 1.0.0 or 1.2.0. *)
SpansMajorReleases(version, major) ==
  version.pre = <<>> =>
    (Within(version, Version(major, 0, 0, <<>>), Version(major + 1, 0, 0, First)) <=> version.core[1] = major)

SpansMinorReleases(version, major, minor) ==
  version.pre = <<>> =>
    (Within(version, Version(major, minor, 0, <<>>), Version(major, minor + 1, 0, First))
      <=> version.core[1] = major /\ version.core[2] = minor)

(* ^0.0.3 has only the versions with this core. *)
SpansPatch(version, low) ==
  Within(version, low, Version(low.core[1], low.core[2], low.core[3] + 1, First))
    <=> version.core = low.core /\ ~Precedes(version, low)

(***************************************************************************)
(* TLC looks at every choice of three samples.                             *)
(***************************************************************************)
vars == <<u, v, w>>

Init == u \in Samples /\ v \in Samples /\ w \in Samples

Next == UNCHANGED vars

Spec == Init /\ [][Next]_vars

TypeOK == u \in Versions /\ v \in Versions /\ w \in Versions

Ordered ==
  /\ ~Precedes(u, u)
  /\ Precedes(u, v) /\ Precedes(v, w) => Precedes(u, w)
  /\ u = v \/ Precedes(u, v) \/ Precedes(v, u)

Desugared ==
  /\ SpansMajor(u, v.core[1])
  /\ SpansMinor(u, v.core[1], v.core[2])
  /\ SpansMajorReleases(u, v.core[1])
  /\ SpansMinorReleases(u, v.core[1], v.core[2])
  /\ SpansPatch(u, v)

(* TLC needs a finite set where Before looks for the first difference. *)
SmallNumbers == 0..60

SmallVersions ==
  [core : {<<0, 0, 0>>, <<0, 0, 1>>, <<0, 1, 0>>, <<0, 1, 1>>, <<1, 0, 0>>, <<1, 1, 0>>},
   pre : {<<>>, << <<0, 0>> >>, << <<0, 2>> >>, << <<1, 48>> >>, << <<1, 48>>, <<0, 1>> >>, << <<1, 48, 49>> >>}]
=============================================================================
