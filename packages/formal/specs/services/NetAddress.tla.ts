// @mutant net/NetAddress.ts :: const makeIpv6 = (w0: number, w1: number, w2: number, w3: number): Ipv6Address => { => const makeIpv6 = (w0: number, w1: number, w3: number, w2: number): Ipv6Address => {
import * as NetAddress from "effect/net/NetAddress"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

type Segment = 0 | 1 | 0xffff

const make = (segments: ReadonlyArray<number>) =>
  Result.getOrThrow(
    NetAddress.ipv6FromSegments(segments as unknown as NetAddress.Ipv6Segments)
  )

/** The longest run of at least two zero segments is written as `::`, the first one if there are several (RFC 5952). */
const format = (segments: ReadonlyArray<number>) => {
  let start = -1
  let length = 1
  for (let i = 0; i < 8; i++) {
    let end = i
    while (end < 8 && segments[end] === 0) end++
    if (end - i > length) {
      start = i
      length = end - i
    }
  }
  const hex = (from: number, to: number) => segments.slice(from, to).map((segment) => segment.toString(16)).join(":")
  return start === -1 ? hex(0, 8) : `${hex(0, start)}::${hex(start + length, 8)}`
}

export const ipv6RoundTrip = (a: Segment, b: Segment, c: 0 | 1, d: 0 | 1, e: 0 | 1, f: 0 | 1, g: 0 | 1) => {
  const segments = [a, c, d, e, f, g, 1 - g, b]
  const address = make(segments)
  const text = NetAddress.formatIp(address)
  check(text === format(segments), `${text} isn't the shortest form`)
  const parsed = Result.getOrThrow(NetAddress.ipv6FromString(text))
  check(NetAddress.ipv6ToSegments(parsed).join() === segments.join(), `${text} is another address`)
  const long = segments.map((segment) => segment.toString(16).padStart(4, "0")).join(":")
  check(NetAddress.formatIp(Result.getOrThrow(NetAddress.ipv6FromString(long))) === text, `${long} is another address`)
}

type Octet = 0 | 9 | 10 | 255

export const ipv4RoundTrip = (a: Octet, b: Octet, c: Octet, port: 0 | 80 | 65535) => {
  const address = Result.getOrThrow(NetAddress.ipv4FromOctets([a, b, c, a]))
  const text = NetAddress.formatIp(address)
  check(text === `${a}.${b}.${c}.${a}`, text)
  check(NetAddress.formatIp(NetAddress.ipFromStringUnsafe(text)) === text, `${text} is another address`)
  const mapped = NetAddress.fromIpv4Mapped(NetAddress.toIpv4Mapped(address))
  check(Option.isSome(mapped) && NetAddress.formatIp(mapped.value) === text, `${text} mapped to IPv6`)
  const socket = NetAddress.formatInet(NetAddress.inetAddressUnsafe(address, port))
  check(socket === `${text}:${port}`, socket)
  check(NetAddress.formatInet(NetAddress.inetAddressFromStringUnsafe(socket)) === socket, `${socket} is another one`)
}

/** Text that isn't an address in the usual form, such as octal numbers, is rejected. */
export const rejectsOtherForms = (
  a: "" | "0" | "00" | "01" | "256" | " 1" | "1 " | "+1" | "0x1" | "1e1",
  isLast: boolean
) => {
  const text = isLast ? `1.1.1.${a}` : `${a}.1.1.1`
  check(Result.isSuccess(NetAddress.ipv4FromString(text)) === (a === "0"), text)
  const other = isLast ? `1::${a}` : `${a}::1`
  check(Result.isSuccess(NetAddress.ipv6FromString(other)) === ["", "0", "00", "01", "256", "1e1"].includes(a), other)
}
