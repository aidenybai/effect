// @heap 10000
// @mutant net/Host.ts :: return host.includes(":") ? `[${host}]:${self.port}` : `${host}:${self.port}` => return `${host}:${self.port}`
// @mutant net/Host.ts :: if (numericLabel.test(labels[labels.length - 1])) { => if (numericLabel.test(labels[0])) {
// @mutant net/Dns.ts :: family === undefined || NetAddress.isFamily(address, family) => family !== undefined || address !== undefined
// @mutant net/AddressResolver.ts :: !(NetAddress.isIpv6Address(address) && NetAddress.isLinkLocal(address)) => !(NetAddress.isIpv4Address(address) && NetAddress.isLinkLocal(address))
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Equal from "effect/Equal"
import * as AddressResolver from "effect/net/AddressResolver"
import * as Dns from "effect/net/Dns"
import * as Host from "effect/net/Host"
import * as NetAddress from "effect/net/NetAddress"
import * as Result from "effect/Result"
import { check, World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const world = new World()

type Label = "a" | "A-1" | "-a" | "a-" | "_x" | "1" | "0x1f" | "" | "a b"

/** A name is read in lower case, reading it again changes nothing, and a name that looks like a number is refused. */
export const readsNames = (a: Label, b: Label, isRooted: boolean) => {
  const input = `${a}.${b}${isRooted ? "." : ""}`
  // `a.` is the name `a` with its root
  if (b === "" && !isRooted) return
  const name = Result.getOrUndefined(Host.domainNameFromString(input))
  const isLabel = (label: Label) => ["a", "A-1", "_x", "1", "0x1f"].includes(label)
  const isValid = isLabel(a) && isLabel(b) && b !== "1" && b !== "0x1f"
  check((name !== undefined) === isValid, `${input} is ${name}`)
  if (name === undefined) return
  check(name === input.toLowerCase() && Host.isDomainName(name), name)
  check(Result.getOrUndefined(Host.domainNameFromString(name)) === name, "read again")
  check(Host.toRelative(Host.toFullyQualified(name)) === Host.toRelative(name), "with and without the root")
  check(Host.isFullyQualified(name) === isRooted, "the root")
}

type HostText = "a.test" | "." | "127.0.0.1" | "::1" | "fe80::1%eth0" | "::ffff:1.2.3.4"

/** A host and port come back from their text, and only addresses of IPv6 have brackets. */
export const hostPorts = (text: HostText, port: 0 | 80 | 65535 | 65536) => {
  const host = Host.hostFromStringUnsafe(text)
  check(Host.formatHost(host) === text, Host.formatHost(host))
  const pair = Result.getOrUndefined(Host.hostPort(host, port))
  check((pair !== undefined) === port < 65536, `the port ${port}`)
  if (pair === undefined) return
  const formatted = Host.formatHostPort(pair)
  check(formatted === (text.includes(":") ? `[${text}]:${port}` : `${text}:${port}`), formatted)
  check(Equal.equals(Host.hostPortFromStringUnsafe(formatted), pair), "read again")
  check(Result.isFailure(Host.hostPortFromString(`${formatted}0`)) || port === 80 || port === 0, "another port")
}

type Address = "10.0.0.1" | "10.0.0.2" | "fe80::1" | "::1"

/** The hosts file gives each name its addresses once and in order. */
export const hostsFile = (a: Address, b: Address, isCommented: boolean) => {
  const hosts = Host.parseHostsFile(`${a} One two\r\n${isCommented ? "#" : ""}${b}\ttwo. # ${a} three\n${b} a_b/c\n`)
  const formatted = (name: string) => hosts.get(name as Host.DomainName)?.map(NetAddress.formatIp).join()
  check(formatted("one") === a, `one: ${formatted("one")}`)
  check(formatted("two") === (isCommented || a === b ? a : `${a},${b}`), `two: ${formatted("two")}`)
  check(hosts.size === 2, "another name")
}

/** Two addresses have different names for the reverse lookup. */
export const reverseNames = (a: Address | "::10" | "1.0.0.10", b: Address | "::10" | "1.0.0.10") => {
  const [first, second] = [a, b].map((text) => Dns.reverseName(NetAddress.ipFromStringUnsafe(text)))
  check((first === second) === (a === b), `${first} and ${second}`)
  check(Host.isDomainName(first), first)
}

/** A lookup gives each address of the family once, and a connection never uses a link-local one without its scope. */
export const lookups = (a: Address, b: Address, family: "IPv4" | "IPv6" | "any") => {
  const dns = Result.getOrThrow(Dns.makeStatic({ hosts: { "a.test": [a], "A.test.": [b] } }))
  const options: Dns.LookupOptions = family === "any" ? {} : { family }
  const isInFamily = (address: string) => family === "any" || (family === "IPv6") === address.includes(":")
  const expected = [...new Set([a, b])].filter(isInFamily)
  const found = world.syncExit(dns.lookup("a.TEST", options))
  const addresses = found._tag === "Success" ? found.value.map(NetAddress.formatIp) : []
  check(addresses.join() === expected.join(), addresses.join())
  const resolved = world.syncExit(AddressResolver.make(dns).resolve("a.test:80", options))
  const targets = resolved._tag === "Success" ? resolved.value.map(NetAddress.formatInet) : []
  const usable = expected.filter((address) => address !== "fe80::1")
  check(targets.join() === usable.map((ip) => ip.includes(":") ? `[${ip}]:80` : `${ip}:80`).join(), targets.join())
  const reversed = world.syncExit(dns.reverse(a))
  check(reversed._tag === "Success" && reversed.value.join() === "a.test", "the name of the address")
}
