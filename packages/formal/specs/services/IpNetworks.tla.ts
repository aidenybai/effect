// @mutant net/IpNetwork.ts :: return self.prefixLength <= other.prefixLength && containsBytes(self, other.address) => return containsBytes(self, other.address)
// @mutant net/IpNetwork.ts :: const wholeBytes = Math.floor(prefixLength / 8) => const wholeBytes = Math.ceil(prefixLength / 8)
// @mutant net/IpNetwork.ts :: BigInt(NetAddress.width(self.address) - self.prefixLength) => BigInt(31 - self.prefixLength)
import * as IpInterface from "effect/net/IpInterface"
import * as IpNetwork from "effect/net/IpNetwork"
import * as NetAddress from "effect/net/NetAddress"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

type Byte = 0 | 127 | 128 | 255
/** Around the ends of a byte. */
type Prefix = 0 | 1 | 23 | 24 | 25 | 31 | 32

const make = (third: Byte, last: Byte) => Result.getOrThrow(NetAddress.ipv4FromOctets([10, 0, third, last]))

/** The number of an address, relative to 10.0.0.0. */
const toNumber = (address: NetAddress.Ipv4Address) => {
  const [first, second, third, last] = NetAddress.ipv4ToOctets(address)
  return (first - 10) * 2 ** 24 + second * 2 ** 16 + third * 2 ** 8 + last
}

/** Contained addresses are those between the first and the last one. */
export const containsAnInterval = (a: Byte, b: Byte, prefix: Prefix, c: Byte, d: Byte) => {
  const network = IpNetwork.fromAddressUnsafe(make(a, b), prefix)
  const other = make(c, d)
  const first = toNumber(IpNetwork.firstAddress(network))
  const last = toNumber(IpNetwork.lastAddress(network))
  check(IpNetwork.contains(network, make(a, b)), "a network without its own address")
  check(IpNetwork.contains(network, other) === (first <= toNumber(other) && toNumber(other) <= last), "contains")
  check(IpNetwork.addressCount(network) === BigInt(last - first + 1), "addressCount")
}

/** `Overlaps` and `ContainsNetwork` of IpNetworks.tla as intervals. */
export const comparesIntervals = (a: Byte, b: Byte, prefix: Prefix, d: Byte, otherPrefix: Prefix) => {
  const network = IpNetwork.fromAddressUnsafe(make(a, b), prefix)
  const other = IpNetwork.fromAddressUnsafe(make(0, d), otherPrefix)
  const [first, last, otherFirst, otherLast] = [network, other].flatMap((self) => [
    toNumber(self.address),
    toNumber(IpNetwork.lastAddress(self))
  ])
  check(
    IpNetwork.containsNetwork(network, other) === (first <= otherFirst && otherLast <= last),
    "containsNetwork"
  )
  const overlaps = first <= otherLast && otherFirst <= last
  check(IpNetwork.overlaps(network, other) === overlaps, "overlaps")
  check(IpNetwork.overlaps(other, network) === overlaps, "overlaps is not symmetric")
}

export const formatsAndParses = (a: Byte, b: Byte, prefix: Prefix) => {
  const network = IpNetwork.fromAddressUnsafe(make(a, b), prefix)
  const parsed = IpNetwork.fromStringUnsafe(IpNetwork.format(network))
  check(IpNetwork.format(parsed) === IpNetwork.format(network) && parsed.prefixLength === prefix, "network")
  const line = IpInterface.format(IpInterface.makeUnsafe(make(a, b), prefix))
  check(IpInterface.format(IpInterface.fromStringUnsafe(line)) === line, "interface")
  check(
    Result.isSuccess(IpNetwork.fromString(line)) === (IpNetwork.format(network) === line),
    "a network with bits after its prefix"
  )
}
