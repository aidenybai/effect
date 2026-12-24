------------------------------ MODULE TrieWords ------------------------------
(***************************************************************************)
(* Trie with the words of Trie.tla.ts: the empty word, a, ab and b.        *)
(***************************************************************************)
VARIABLES trie, published

Abstract == INSTANCE Trie WITH Words <- {<<>>, <<1>>, <<1, 2>>, <<2>>}, Values <- {1, 2}, NoValue <- 0

Spec == Abstract!Spec

TypeOK == Abstract!TypeOK
=============================================================================
