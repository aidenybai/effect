----------------------------- MODULE Dictionary -----------------------------
(***************************************************************************)
(* The dictionary order on lists over any letters with a strict total      *)
(* order.  Lexicographic.tla has it for letters that are integers.  SemVer *)
(* needs it twice: a prerelease is a list of identifiers, and most         *)
(* identifiers are lists of characters.                                    *)
(***************************************************************************)
EXTENDS Integers, Sequences

(* R is a set of pairs: <<a, b>> \in R says that a comes before b. *)
IsStrictOrder(R, S) ==
  /\ R \subseteq S \X S
  /\ \A a \in S : <<a, a>> \notin R
  /\ \A a, b, c \in S : <<a, b>> \in R /\ <<b, c>> \in R => <<a, c>> \in R
  /\ \A a, b \in S : a = b \/ <<a, b>> \in R \/ <<b, a>> \in R

SameUntil(a, b, n) == \A i \in 1..(n - 1) : a[i] = b[i]

(* The lists differ first at n, where a ends or has the earlier letter. *)
BeforeAt(R, a, b, n) ==
  /\ n <= Len(b)
  /\ n <= Len(a) + 1
  /\ SameUntil(a, b, n)
  /\ n <= Len(a) => <<a[n], b[n]>> \in R

Before(R, a, b) == \E n \in Nat \ {0} : BeforeAt(R, a, b, n)
=============================================================================
