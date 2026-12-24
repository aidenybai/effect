-------------------------------- MODULE Trie --------------------------------
(***************************************************************************)
(* effect/Trie.  A persistent map from words to values.  A word is a       *)
(* sequence of UTF-16 code units, and the empty word is one too.           *)
(***************************************************************************)
EXTENDS Lexicographic, FiniteSets

CONSTANTS Words, Values, NoValue

ASSUME Types == Words \subseteq Seq(Int) /\ IsFiniteSet(Words) /\ NoValue \notin Values

(* A later step changes `trie` and may not change `published`. *)
VARIABLES trie, published

vars == <<trie, published>>

Tries == [Words -> Values \cup {NoValue}]

Held(t) == {w \in Words : t[w] # NoValue}

Init ==
  /\ trie = [w \in Words |-> NoValue]
  /\ published = trie

Insert(w, v) ==
  /\ trie' = [trie EXCEPT ![w] = v]
  /\ UNCHANGED published

Remove(w) ==
  /\ trie' = [trie EXCEPT ![w] = NoValue]
  /\ UNCHANGED published

Publish ==
  /\ published' = trie
  /\ UNCHANGED trie

Next ==
  \/ \E w \in Words, v \in Values : Insert(w, v)
  \/ \E w \in Words : Remove(w)
  \/ Publish

Spec == Init /\ [][Next]_vars

TypeOK == trie \in Tries /\ published \in Tries

(* What longestPrefixOf(t, word) answers. *)
IsLongestPrefix(t, p, word) ==
  /\ p \in Held(t)
  /\ IsPrefix(p, word)
  /\ \A q \in Held(t) \ {p} : IsPrefix(q, word) => Len(q) < Len(p)

(* What the iterators yield: every word that t holds, once, in dictionary order. *)
IsListing(t, list) ==
  /\ {list[i] : i \in 1..Len(list)} = Held(t)
  /\ \A i, j \in 1..Len(list) : i < j => Less(list[i], list[j])

(* A step changes at most one word. *)
OneWord == \E w \in Words : \A other \in Words \ {w} : trie'[other] = trie[other]
=============================================================================
