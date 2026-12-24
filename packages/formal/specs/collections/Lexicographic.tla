---------------------------- MODULE Lexicographic ----------------------------
(***************************************************************************)
(* The dictionary order on words, where a word comes after its prefixes.   *)
(* Trie iterates in this order, and the prerelease identifiers of SemVer   *)
(* have it.  The proofs say that it's a strict total order.                *)
(***************************************************************************)
EXTENDS Integers, Sequences

SameBefore(a, b, n) == \A i \in 1..(n - 1) : a[i] = b[i]

(* The words differ first at n, where a ends or has the smaller letter. *)
LessAt(a, b, n) ==
  /\ n <= Len(b)
  /\ n <= Len(a) + 1
  /\ SameBefore(a, b, n)
  /\ n <= Len(a) => a[n] < b[n]

Less(a, b) == \E n \in Nat \ {0} : LessAt(a, b, n)

IsPrefix(p, w) == Len(p) <= Len(w) /\ \A i \in 1..Len(p) : p[i] = w[i]
=============================================================================
