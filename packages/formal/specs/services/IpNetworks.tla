----------------------------- MODULE IpNetworks ------------------------------
(* Networks of addresses that are Width bits long. An address belongs to a  *)
(* network when the first prefix bits agree.                                *)
EXTENDS Integers

CONSTANT Width

ASSUME WidthType == Width \in Nat

Bits == 1..Width
Address == [Bits -> {0, 1}]

(* The bits after the prefix are zero. *)
Network ==
  {network \in [address: Address, prefix: 0..Width]:
     \A i \in Bits: i > network.prefix => network.address[i] = 0}

Contains(network, address) == \A i \in Bits: i <= network.prefix => address[i] = network.address[i]

(* What IpNetwork.ts computes. *)
Masked(address, prefix) ==
  [address |-> [i \in Bits |-> IF i <= prefix THEN address[i] ELSE 0], prefix |-> prefix]
Last(network) == [i \in Bits |-> IF i <= network.prefix THEN network.address[i] ELSE 1]
ContainsNetwork(outer, inner) == outer.prefix <= inner.prefix /\ Contains(outer, inner.address)
Overlaps(a, b) == IF a.prefix <= b.prefix THEN Contains(a, b.address) ELSE Contains(b, a.address)
=============================================================================
