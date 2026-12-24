-------------------------- MODULE IpNetworksProofs ---------------------------
EXTENDS IpNetworks, TLAPS

THEOREM MaskedIsTheNetwork ==
  ASSUME NEW address \in Address, NEW prefix \in 0..Width
  PROVE  /\ Masked(address, prefix) \in Network
         /\ Contains(Masked(address, prefix), address)
         /\ \A network \in Network: network.prefix = prefix /\ Contains(network, address)
              => network = Masked(address, prefix)
<1> USE WidthType DEF Masked, Network, Address, Bits, Contains
<1>1. Masked(address, prefix) \in Network
  OBVIOUS
<1>2. Contains(Masked(address, prefix), address)
  OBVIOUS
<1>3. ASSUME NEW network \in Network, network.prefix = prefix, Contains(network, address)
      PROVE network = Masked(address, prefix)
  <2>1. network.address = [i \in Bits |-> IF i <= prefix THEN address[i] ELSE 0]
    BY <1>3
  <2> QED BY <1>3, <2>1
<1> QED BY <1>1, <1>2, <1>3

THEOREM Ends ==
  ASSUME NEW network \in Network
  PROVE  /\ Contains(network, network.address)
         /\ Last(network) \in Address
         /\ Contains(network, Last(network))
  BY WidthType DEF Network, Address, Bits, Contains, Last

(* The check of the prefixes and one address is enough for all addresses. *)
THEOREM ContainsAll ==
  ASSUME NEW outer \in Network, NEW inner \in Network
  PROVE  ContainsNetwork(outer, inner)
           <=> \A address \in Address: Contains(inner, address) => Contains(outer, address)
<1> USE WidthType DEF Network, Address, Bits, Contains, ContainsNetwork
<1>1. ASSUME ContainsNetwork(outer, inner), NEW address \in Address, Contains(inner, address)
      PROVE Contains(outer, address)
  BY <1>1
<1>2. ASSUME \A address \in Address: Contains(inner, address) => Contains(outer, address)
      PROVE ContainsNetwork(outer, inner)
  <2>1. Contains(outer, inner.address)
    BY <1>2
  <2>2. ASSUME inner.prefix < outer.prefix PROVE FALSE
    <3> DEFINE bit == inner.prefix + 1
               other == [inner.address EXCEPT ![bit] = 1 - outer.address[bit]]
    <3>1. bit \in Bits /\ outer.address[bit] \in {0, 1}
      BY <2>2
    <3>2. other \in Address /\ Contains(inner, other)
      BY <3>1
    <3>3. Contains(outer, other)
      BY <1>2, <3>2
    <3>4. other[bit] = 1 - outer.address[bit] /\ other[bit] = outer.address[bit]
      BY <2>2, <3>1, <3>3
    <3> QED BY <3>1, <3>4
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2

THEOREM OverlapsIsAShared ==
  ASSUME NEW a \in Network, NEW b \in Network
  PROVE  Overlaps(a, b) <=> \E address \in Address: Contains(a, address) /\ Contains(b, address)
  BY WidthType DEF Network, Address, Bits, Contains, Overlaps

(* Two networks are nested or have no address in common. *)
THEOREM NestedOrDisjoint ==
  ASSUME NEW a \in Network, NEW b \in Network, Overlaps(a, b)
  PROVE  ContainsNetwork(a, b) \/ ContainsNetwork(b, a)
  BY WidthType DEF Network, Overlaps, ContainsNetwork

THEOREM PartialOrder ==
  ASSUME NEW a \in Network, NEW b \in Network, NEW c \in Network
  PROVE  /\ ContainsNetwork(a, a)
         /\ ContainsNetwork(a, b) /\ ContainsNetwork(b, c) => ContainsNetwork(a, c)
         /\ ContainsNetwork(a, b) /\ ContainsNetwork(b, a) => a = b
<1> USE WidthType DEF Network, Address, Bits, Contains, ContainsNetwork
<1>1. ContainsNetwork(a, a)
  OBVIOUS
<1>2. ContainsNetwork(a, b) /\ ContainsNetwork(b, c) => ContainsNetwork(a, c)
  OBVIOUS
<1>3. ASSUME ContainsNetwork(a, b), ContainsNetwork(b, a) PROVE a = b
  <2>1. a.prefix = b.prefix
    BY <1>3
  <2>2. \A i \in Bits: a.address[i] = b.address[i]
    BY <1>3, <2>1
  <2>3. a.address = b.address
    BY <2>2
  <2> QED BY <2>1, <2>3
<1> QED BY <1>1, <1>2, <1>3
=============================================================================
