// @heap 10000
// @mutant protobuf/internal/resolve.ts :: if (numbers.has(out.number)) fail => if (numbers.has(-1)) fail
// @mutant protobuf/internal/resolve.ts :: oneof === undefined ? features : merge(features, oneof.proto.options?.features) => features
// @mutant protobuf/internal/resolve.ts :: field.options?.packed === false => field.options === undefined
// @mutant protobuf/internal/resolve.ts :: (type.kind === "scalar" && type.scalar !== "string" && type.scalar !== "bytes") => type.kind === "scalar"
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that decode.
import "./utf8.ts"
import * as ProtobufDescriptor from "effect/protobuf/ProtobufDescriptor"
import * as ProtobufMessage from "effect/protobuf/ProtobufMessage"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

type File = ProtobufDescriptor.FileDescriptorProto
type Outcome = Result.Result<ProtobufDescriptor.Registry, ProtobufDescriptor.ProtobufDescriptorError>

const make = (...files: ReadonlyArray<object>): Outcome => ProtobufDescriptor.make(files as ReadonlyArray<File>)

type Edition = "none" | "proto2" | "proto3" | "2023" | "2024" | "2026"

const syntaxOf = (edition: Edition) => {
  if (edition === "none") return {}
  if (edition === "proto2" || edition === "proto3") return { syntax: edition }
  return { syntax: "editions", edition: { 2023: 1000, 2024: 1001, 2026: 1002 }[edition] }
}

type Level = "file" | "message" | "oneof" | "field"
const types = { int32: 5, string: 9, bool: 8, bytes: 12, message: 11, enum: 14 }
type Type = keyof typeof types

const fileWith = (edition: Edition, field: object, options: Partial<Record<Level, object>> = {}) => {
  const of = (level: Level) => options[level] === undefined ? {} : { options: { features: options[level] } }
  return {
    name: "a.proto",
    package: "a",
    ...syntaxOf(edition),
    ...of("file"),
    enum_type: [{ name: "E", value: [{ name: "ZERO", number: 0 }] }],
    message_type: [{
      name: "M",
      ...of("message"),
      field: [{ name: "f", number: 1, ...of("field"), ...field }],
      ...("oneof_index" in field ? { oneof_decl: [{ name: "o", ...of("oneof") }] } : {})
    }]
  }
}

const typeOf = (type: Type) => ({
  type: types[type],
  ...(type === "message" ? { type_name: ".a.M" } : type === "enum" ? { type_name: ".a.E" } : {})
})

const fieldOf = (outcome: Outcome): any => Result.getOrThrow(outcome).getMessage("a.M")!.fields[0]

/** The presence, packing and checks of a field follow from the edition of its file, as protobuf.dev tables them. */
export const editionsDecideTheFeatures = (
  edition: Edition,
  type: Type,
  form: "singular" | "required" | "optional" | "oneof" | "repeated"
) => {
  const isOld = edition === "none" || edition === "proto2"
  const field = {
    ...typeOf(type),
    label: form === "repeated" ? 3 : form === "required" ? 2 : 1,
    ...(form === "oneof" ? { oneof_index: 0 } : {}),
    // The compiler adds a oneof for an optional field of proto3.
    ...(form === "optional" && edition === "proto3" ? { proto3_optional: true, oneof_index: 0 } : {})
  }
  if (form === "required" && !isOld) return
  const registry = Result.getOrThrow(make(fileWith(edition, field)))
  const [resolved]: ReadonlyArray<any> = registry.getMessage("a.M")!.fields
  check(registry.getFile("a.proto")!.edition === (edition === "none" ? "proto2" : edition), "another edition")
  if (form === "repeated") {
    check(resolved.kind === "list", `the kind is ${resolved.kind}`)
    const isPackable = type === "int32" || type === "bool" || type === "enum"
    check(resolved.packed === (isPackable && !isOld), `packed is ${resolved.packed}`)
  } else {
    const isImplicit = edition === "proto3" && form === "singular" && type !== "message"
    const presence = form === "required" ? "required" : isImplicit ? "implicit" : "explicit"
    check(resolved.presence === presence, `the presence is ${resolved.presence}`)
    check((resolved.oneof?.name === "o") === (form === "oneof"), "another oneof")
  }
  if (resolved.type.kind === "scalar") check(resolved.type.validateUtf8 === !isOld, "another check of text")
  if (resolved.type.kind === "enum") check(resolved.type.enum.open === !isOld, "another kind of enum")
}

type Choice = "none" | "explicit" | "implicit"

/** A feature comes from the innermost level that sets it. */
export const innerLevelsWin = (file: Choice, message: Choice, field: Choice, edition: "2023" | "2024") => {
  const set = (choice: Choice) => choice === "none" ? undefined : { field_presence: choice === "explicit" ? 1 : 2 }
  const resolved = fieldOf(make(fileWith(edition, { type: 5, label: 1 }, {
    file: set(file),
    message: set(message),
    field: set(field)
  } as any)))
  const expected = [field, message, file].find((choice) => choice !== "none") ?? "explicit"
  check(resolved.presence === expected, `the presence is ${resolved.presence} instead of ${expected}`)
}

/** The features of a oneof are those of its members, unless they set them. */
export const membersInheritFromTheirOneof = (
  message: "none" | "verify" | "skip",
  oneof: "none" | "verify" | "skip",
  field: "none" | "verify" | "skip"
) => {
  const set = (choice: "none" | "verify" | "skip") =>
    choice === "none" ? undefined : { utf8_validation: choice === "verify" ? 2 : 3 }
  const resolved = fieldOf(make(fileWith("2023", { type: 9, label: 1, oneof_index: 0 }, {
    message: set(message),
    oneof: set(oneof),
    field: set(field)
  } as any)))
  const expected = [field, oneof, message].find((choice) => choice !== "none") ?? "verify"
  check(resolved.type.validateUtf8 === (expected === "verify"), "another check of text")
}

/** In proto2 and proto3, `packed` decides for the field. */
export const packedOptionsWin = (edition: "proto2" | "proto3", packed: boolean, type: "int32" | "string") => {
  const resolved = fieldOf(make(fileWith(edition, { ...typeOf(type), label: 3, options: { packed } })))
  check(resolved.packed === (packed && type === "int32"), `packed is ${resolved.packed}`)
}

type Fault =
  | "none"
  | "number0"
  | "numberTooLarge"
  | "fraction"
  | "sameNumber"
  | "sameName"
  | "sameMessage"
  | "sameFile"
  | "missingImport"
  | "cycle"
  | "missingType"
  | "relativeType"
  | "noType"
  | "noName"
  | "oneofIndex"
  | "repeatedOneof"
  | "edition"
  | "syntax"
  | "emptyEnum"
  | "floatKey"

const field = { name: "f", number: 1, type: 5, label: 1 }
const messageWith = (...fields: ReadonlyArray<object>) => ({
  name: "a.proto",
  package: "a",
  syntax: "proto3",
  message_type: [{ name: "M", field: fields, oneof_decl: [{ name: "o" }] }]
})

const faulty = (fault: Fault): ReadonlyArray<object> => {
  switch (fault) {
    case "none":
      return [messageWith(field, { ...field, name: "g", number: 536870911 })]
    case "number0":
      return [messageWith({ ...field, number: 0 })]
    case "numberTooLarge":
      return [messageWith({ ...field, number: 536870912 })]
    case "fraction":
      return [messageWith({ ...field, number: 1.5 })]
    case "sameNumber":
      return [messageWith(field, { ...field, name: "g" })]
    case "sameName":
      return [messageWith(field, { ...field, number: 2 })]
    case "sameMessage":
      return [messageWith(field), { ...messageWith(field), name: "b.proto" }]
    case "sameFile":
      return [messageWith(field), { name: "a.proto" }]
    case "missingImport":
      return [{ ...messageWith(field), dependency: ["b.proto"] }]
    case "cycle":
      return [{ ...messageWith(field), dependency: ["b.proto"] }, { name: "b.proto", dependency: ["a.proto"] }]
    case "missingType":
      return [messageWith({ ...field, type: 11, type_name: ".a.N" })]
    case "relativeType":
      return [messageWith({ ...field, type: 11, type_name: "M" })]
    case "noType":
      return [messageWith({ ...field, type: undefined })]
    case "noName":
      return [messageWith({ ...field, name: undefined })]
    case "oneofIndex":
      return [messageWith({ ...field, oneof_index: 1 })]
    case "repeatedOneof":
      return [messageWith({ ...field, label: 3, oneof_index: 0 })]
    case "edition":
      return [{ ...messageWith(field), syntax: "editions", edition: 999 }]
    case "syntax":
      return [{ ...messageWith(field), syntax: "proto4" }]
    case "emptyEnum":
      return [{ ...messageWith(field), enum_type: [{ name: "E" }] }]
    case "floatKey":
      return [{
        ...messageWith({ ...field, type: 11, type_name: ".a.Entry", label: 3 }),
        message_type: [
          { name: "M", field: [{ ...field, type: 11, type_name: ".a.Entry", label: 3 }] },
          {
            name: "Entry",
            field: [{ ...field, name: "key", type: 2 }, { ...field, name: "value", number: 2 }],
            options: { map_entry: true }
          }
        ]
      }]
  }
}

/** Invalid files are a failure with a message, not a defect, and valid ones resolve. */
export const invalidFilesFail = (fault: Fault) => {
  const outcome = make(...faulty(fault))
  check(Result.isSuccess(outcome) === (fault === "none"), `${fault} gives a ${outcome._tag}`)
  if (Result.isFailure(outcome)) {
    check(outcome.failure._tag === "ProtobufDescriptorError" && outcome.failure.message !== "", "no message")
  }
}

/** Files resolve in any order, to the same objects from each side. */
export const orderDoesNotMatter = (order: "abc" | "acb" | "bac" | "bca" | "cab" | "cba") => {
  const files: Record<string, object> = {
    a: { name: "a", package: "p", message_type: [{ name: "A", extension_range: [{ start: 100, end: 200 }] }] },
    b: {
      name: "b",
      package: "p",
      dependency: ["a"],
      message_type: [{ name: "B", field: [{ ...field, type: 11, type_name: ".p.A" }] }],
      extension: [{ ...field, name: "x", number: 100, extendee: ".p.A" }]
    },
    c: {
      name: "c",
      package: "p",
      dependency: ["a", "b"],
      service: [{
        name: "S",
        method: [{ name: "Do", input_type: ".p.A", output_type: ".p.B", server_streaming: true }]
      }]
    }
  }
  const registry = Result.getOrThrow(make(...[...order].map((name) => files[name])))
  check(registry.files.map((file) => file.name).join("") === "abc", "a file comes before its dependency")
  const [a, b] = [registry.getMessage("p.A")!, registry.getMessage("p.B")!]
  const [reference] = b.fields as ReadonlyArray<any>
  check(reference.type.message === a && reference.parent === b, "a field refers to another message")
  const extension = registry.getExtension("p.x")!
  check(registry.findExtension("p.A", 100) === extension && extension.extendee === a, "another extension")
  check(registry.findExtension("p.A", 101) === undefined, "finds an extension that isn't there")
  const [method] = registry.getService("p.S")!.methods
  check(method.input === a && method.output === b, "a method has other messages")
  check(method.serverStreaming && !method.clientStreaming && method.idempotency === "unknown", "another method")
  check(registry.getMessage("A") === undefined, "a name without its package is found")
}

const describe = (file: ProtobufDescriptor.FileDescriptor): string => {
  const ofMessage = (message: ProtobufDescriptor.MessageDescriptor): string =>
    `${message.typeName}{${
      message.fields.map((one: any) =>
        `${one.name}=${one.number}:${one.kind}:${one.presence}:${one.packed}:${one.type.kind}:${
          one.type.scalar ?? one.type.enum?.typeName ?? one.type.message?.typeName
        }`
      )
    }}${message.enums.map(ofEnum)}${message.messages.map(ofMessage)}`
  const ofEnum = (one: ProtobufDescriptor.EnumDescriptor): string =>
    `${one.typeName}<${one.values.map((value) => `${value.name}=${value.number}`)}>`
  return `${file.name}:${file.edition}${file.messages.map(ofMessage)}${file.enums.map(ofEnum)}`
}

/** `descriptor.proto` describes itself: written with its own messages, it reads back as the same descriptors. */
export const descriptorsDescribeThemselves = (isAgain: boolean) => {
  const { FileDescriptorSet, descriptorFile } = ProtobufDescriptor
  const bytes = Result.getOrThrow(ProtobufMessage.encode(FileDescriptorSet)({ file: [descriptorFile.proto] }))
  const [file] = Result.getOrThrow(ProtobufDescriptor.fromFileDescriptorSet(bytes)).files
  const twice = () => Result.getOrThrow(ProtobufDescriptor.make([file.proto])).files[0]
  check(describe(isAgain ? twice() : file) === describe(descriptorFile), "the descriptors differ")
}

/** Bytes that aren't a set of files are a failure. */
export const otherBytesFail = (bytes: "cut" | "tagZero" | "empty") => {
  const outcome = ProtobufDescriptor.fromFileDescriptorSet(
    Uint8Array.from(bytes === "cut" ? [10, 5, 1] : bytes === "tagZero" ? [0, 1] : [])
  )
  check(Result.isSuccess(outcome) === (bytes === "empty"), `${bytes} gives a ${outcome._tag}`)
}
