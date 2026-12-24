-------------------------------- MODULE Chunk --------------------------------
(***************************************************************************)
(* effect/Chunk.  A slot holds one version of a persistent sequence.  The  *)
(* source keeps a version as an array, a window on another chunk, or a     *)
(* tree of concatenations; none of that may show.  The proofs hold the     *)
(* equation that each branch of appendAll, take, drop and reverse uses.    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Versions, Elements, MaxLength

ASSUME LimitType == MaxLength \in Nat

VARIABLE chunks

Take(s, n) == SubSeq(s, 1, n)

Drop(s, n) == SubSeq(s, n + 1, Len(s))

(* The window that a slice shows: `length` elements after the first `offset`. *)
Window(s, offset, length) == SubSeq(s, offset + 1, offset + length)

Reverse(s) == [i \in 1..Len(s) |-> s[Len(s) + 1 - i]]

Init == chunks = [slot \in Versions |-> <<>>]

Put(slot, value) == chunks' = [chunks EXCEPT ![slot] = value]

(* What a program adds in one step: an element or two. *)
Pieces == [1..1 -> Elements] \cup [1..2 -> Elements]

Next ==
  \E self, that, result \in Versions :
    \/ \E piece \in Pieces :
         /\ Len(chunks[self]) + Len(piece) <= MaxLength
         /\ Put(result, chunks[self] \o piece) \/ Put(result, piece \o chunks[self])
    \/ /\ Len(chunks[self]) + Len(chunks[that]) <= MaxLength
       /\ Put(result, chunks[self] \o chunks[that])
    \/ \E n \in 0..Len(chunks[self]) :
         \/ Put(result, Take(chunks[self], n))
         \/ Put(result, Drop(chunks[self], n))
    \/ Put(result, Reverse(chunks[self]))

Spec == Init /\ [][Next]_chunks

TypeOK == chunks \in [Versions -> Seq(Elements)]

Isolated == \A self, that \in Versions : chunks'[self] # chunks[self] /\ chunks'[that] # chunks[that] => self = that
=============================================================================
