#!/usr/bin/env python3
"""Extract an exported WebAssembly function and its local call closure from a
compiled .wasm (or .wat) module into CertiMoon's `@wasm.code_of_wat` format.

With wasm-tools installed both formats are validated and printed before
extraction. Without it only flat WAT is accepted, without Wasm validation.
Bindings use dense closure ordinals, but call operands retain module indices.
Repeat --export to extract a union with one entry per reachable function.
List --theory-programs once in ascending original function index order.

Usage:
    python3 tools/extract_wasm_export.py \
        --wasm _build/wasm/release/build/moonbit-community/certimoon/binverify/bsearch/bsearch.wasm \
        --export binary_search \
        --prefix bsearch \
        --write binverify/bsearch/bsearch_code_test.mbt

    python3 tools/extract_wasm_export.py \
        --wasm _build/wasm/release/build/moonbit-community/certimoon/binverify/bsearch/bsearch.wasm \
        --export binary_search \
        --prefix bsearch \
        --check binverify/bsearch/bsearch_code_test.mbt \
        --theory binverify/bsearch/__snapshot__/theory.md \
        --theory-programs bsearch_array_length_code,bsearch_check_range_code,bsearch_code
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
import difflib
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import textwrap

NATURAL_ALIGN = {
    "v128.load": 16,
    "v128.store": 16,
    "i32.load": 4,
    "i32.store": 4,
    "i64.load": 8,
    "i64.store": 8,
    "i32.load8_s": 1,
    "i32.load8_u": 1,
    "i32.store8": 1,
    "i32.load16_s": 2,
    "i32.load16_u": 2,
    "i32.store16": 2,
    "i64.load8_s": 1,
    "i64.load8_u": 1,
    "i64.store8": 1,
    "i64.load16_s": 2,
    "i64.load16_u": 2,
    "i64.store16": 2,
    "i64.load32_s": 4,
    "i64.load32_u": 4,
    "i64.store32": 4,
}

SUPPORTED_PLAIN = {
    "unreachable",
    "nop",
    "drop",
    "select",
    "return",
    "memory.size",
    "memory.grow",
    "memory.copy",
    "memory.fill",
    "i16x8.splat",
    "i32x4.splat",
    "i16x8.extend_low_i8x16_u",
    "i16x8.extend_high_i8x16_u",
    "i16x8.extadd_pairwise_i8x16_u",
    "i32x4.extadd_pairwise_i16x8_u",
    "i16x8.add",
    "i32x4.add",
    "i32x4.extmul_low_i16x8_u",
    "i32x4.extmul_high_i16x8_u",
}
for _ty in ("i32", "i64"):
    for _op in (
        "clz",
        "ctz",
        "popcnt",
        "extend8_s",
        "extend16_s",
        "eqz",
        "add",
        "sub",
        "mul",
        "div_s",
        "div_u",
        "rem_s",
        "rem_u",
        "and",
        "or",
        "xor",
        "shl",
        "shr_s",
        "shr_u",
        "rotl",
        "rotr",
        "eq",
        "ne",
        "lt_s",
        "lt_u",
        "gt_s",
        "gt_u",
        "le_s",
        "le_u",
        "ge_s",
        "ge_u",
    ):
        SUPPORTED_PLAIN.add(f"{_ty}.{_op}")
SUPPORTED_PLAIN.add("i64.extend32_s")

INDEX_OPS = {
    "local.get",
    "local.set",
    "local.tee",
    "global.get",
    "global.set",
    "br",
    "br_if",
    "call",
}

Wat = str | list["Wat"]


@dataclass(frozen=True)
class WasmType:
    params: tuple[str, ...]
    results: tuple[str, ...]


@dataclass(frozen=True)
class WasmFunc:
    index: int
    name: str | None
    params: tuple[str, ...]
    results: tuple[str, ...]
    locals: tuple[str, ...]
    body: list[Wat]


@dataclass(frozen=True)
class WasmGlobal:
    index: int
    valtype: str
    mutable: bool
    init: int


@dataclass(frozen=True)
class WasmDataSegment:
    index: int
    offset: int
    data: bytes


@dataclass(frozen=True)
class ExtractedFunc:
    new_index: int
    orig_index: int
    exports: tuple[str, ...]
    callees: tuple[int, ...]
    params: tuple[str, ...]
    results: tuple[str, ...]
    locals: tuple[str, ...]
    wat: str

    @property
    def export_name(self) -> str | None:
        """Single-name view for callers that do not need export aliases."""
        return self.exports[0] if self.exports else None


@dataclass(frozen=True)
class WasmMemory:
    minimum: int
    maximum: int | None


@dataclass(frozen=True)
class WasmModule:
    types: dict[int, WasmType]
    func_names: dict[str, int]
    global_names: dict[str, int]
    exports: dict[str, int]
    funcs: dict[int, WasmFunc]
    producer: str | None
    globals: list[WasmGlobal]
    data: list[WasmDataSegment]
    memory: WasmMemory | None


def find_wasm_tools() -> str | None:
    return shutil.which("wasm-tools") or shutil.which(str(Path.home() / ".cargo/bin/wasm-tools"))


def disassemble_wasm(
    path: Path, artifact: bytes | None = None, wasm_tools: str | None = None
) -> str:
    """Validate and print exactly the bytes whose SHA-256 goes into the bindings."""
    if artifact is None:
        artifact = path.read_bytes()
    if wasm_tools is None:
        wasm_tools = find_wasm_tools()
    if not wasm_tools:
        if path.suffix == ".wat":
            print("warning: wasm-tools unavailable, reading unvalidated flat WAT", file=sys.stderr)
            return artifact.decode("utf-8")
        raise RuntimeError("wasm-tools is required for binary Wasm input")
    for command in ("validate", "print"):
        result = subprocess.run(
            [wasm_tools, command, "-"], input=artifact, capture_output=True
        )
        if result.returncode:
            detail = result.stderr.decode("utf-8", errors="replace").strip()
            raise ValueError(f"wasm-tools {command} failed for {path}: {detail}")
    return result.stdout.decode("utf-8")


# Read balanced module fields, never treating comments or parentheses inside
# data strings as syntax. Index comments in printed WAT are not authoritative:
# the order of declarations (including imports) determines the indices.
WAT_TOKEN = re.compile(r';;[^\n]*|\(;|\$?"(?:[^"\\]|\\.)*"|[()]|[^\s();"]+')
COMMENT_DELIMITER = re.compile(r"\(;|;\)")


def module_fields(wat: str) -> list[list[Wat]]:
    stack: list[list[Wat]] = [[]]
    pos = 0
    while pos < len(wat):
        if wat[pos].isspace():
            pos += 1
            continue
        match = WAT_TOKEN.match(wat, pos)
        if not match:
            raise ValueError(f"invalid WAT near {wat[pos:pos + 40]!r}")
        pos = match.end()
        token = match[0]
        if token.startswith(";;"):
            continue
        if token == "(;":
            depth = 1
            while depth:
                delimiter = COMMENT_DELIMITER.search(wat, pos)
                if not delimiter:
                    raise ValueError("unterminated WAT block comment")
                depth += 1 if delimiter[0] == "(;" else -1
                pos = delimiter.end()
        elif token == "(":
            stack.append([])
        elif token == ")":
            if len(stack) == 1:
                raise ValueError("unexpected ')' in WAT")
            item = stack.pop()
            stack[-1].append(item)
        else:
            stack[-1].append(token)
    if len(stack) != 1 or len(stack[0]) != 1 or stack[0][0][:1] != ["module"]:
        raise ValueError("expected a single balanced WAT module")
    fields = stack[0][0][1:]
    if fields and is_name(fields[0]):
        fields = fields[1:]
    if any(not isinstance(f, list) or not f for f in fields):
        raise ValueError("malformed WAT module field")
    return fields


def is_name(item: Wat) -> bool:
    return isinstance(item, str) and item.startswith("$")


def integer_bits(literal: str, bits: int) -> int:
    """WAT permits signed or unsigned notation for the same bit pattern."""
    value = int(literal, 0)
    if not -(1 << (bits - 1)) <= value < (1 << bits):
        raise ValueError(f"i{bits} constant out of range: {literal}")
    return value % (1 << bits)


def parse_global(index: int, args: list[Wat]) -> WasmGlobal:
    if not args:
        raise ValueError(f"missing global initializer at index {index}")
    ty, *init = args
    mutable = isinstance(ty, list) and ty[:1] == ["mut"] and len(ty) == 2
    if mutable:
        ty = ty[1]
    if len(init) == 1 and isinstance(init[0], list):
        init = init[0]
    if (
        ty not in ("i32", "i64")
        or len(init) != 2
        or init[0] != f"{ty}.const"
        or not isinstance(init[1], str)
    ):
        raise ValueError(f"unsupported global initializer or type at index {index}: {args!r}")
    return WasmGlobal(index, ty, mutable, integer_bits(init[1], int(ty[1:])))


def parse_data_segment(index: int, args: list[Wat]) -> WasmDataSegment:
    if args and args[0] == ["memory", "0"]:
        args = args[1:]
    if not args or not isinstance(args[0], list):
        raise ValueError(f"passive data segment {index} is unsupported")
    offset, *payload = args
    if offset[:1] == ["offset"]:
        offset = offset[1:]
        if len(offset) == 1 and isinstance(offset[0], list):
            offset = offset[0]
    if (
        len(offset) != 2
        or offset[0] != "i32.const"
        or not isinstance(offset[1], str)
        or not all(isinstance(s, str) and s.startswith('"') for s in payload)
    ):
        raise ValueError(f"unsupported data segment {index}: {args!r}")
    data = parse_wat_string_literals(" ".join(payload))
    return WasmDataSegment(index, integer_bits(offset[1], 32), data)


def valtypes(clauses: list[Wat], kind: str) -> tuple[str, ...]:
    return tuple(
        t
        for c in clauses if isinstance(c, list) and c[:1] == [kind]
        for t in c[1:] if not is_name(t)
    )


def parse_module_wat(wat: str) -> WasmModule:
    """Parse the flat instruction syntax emitted by wasm-tools print."""
    types: dict[int, WasmType] = {}
    type_names: dict[str, int] = {}
    export_refs: dict[str, str] = {}
    func_names: dict[str, int] = {}
    global_names: dict[str, int] = {}
    funcs: dict[int, WasmFunc] = {}
    globals_: list[WasmGlobal] = []
    data: list[WasmDataSegment] = []
    memory = None
    producer = None
    next_func_idx = 0
    for field in module_fields(wat):
        kind, *args = field
        imported = kind == "import"
        if imported:
            _, _, desc = args
            kind, *args = desc
            if kind in ("memory", "global"):
                raise ValueError(f"imported {kind} is unsupported")
        name = args.pop(0) if args and is_name(args[0]) else None
        if kind == "start":
            raise ValueError("Wasm start section is unsupported")
        if kind == "memory":
            if memory is not None:
                raise ValueError("multi-memory modules are unsupported")
            if "i64" in args:
                raise ValueError("memory64 is unsupported")
            if "shared" in args:
                raise ValueError("shared memory is unsupported")
            if len(args) not in (1, 2) or not all(isinstance(a, str) for a in args):
                raise ValueError(f"unsupported memory declaration: {field!r}")
            memory = WasmMemory(int(args[0], 0), int(args[1], 0) if len(args) == 2 else None)
        elif kind == "global":
            if name:
                global_names[name] = len(globals_)
            globals_.append(parse_global(len(globals_), args))
        elif kind == "data":
            data.append(parse_data_segment(len(data), args))
        elif kind == "rec":
            raise ValueError("recursive Wasm type groups are unsupported")
        elif kind == "type":
            if len(args) != 1 or args[0][:1] != ["func"]:
                raise ValueError(f"unsupported Wasm type: {field!r}")
            if name:
                type_names[name] = len(types)
            types[len(types)] = WasmType(valtypes(args[0], "param"), valtypes(args[0], "result"))
        elif kind == "export":
            export, desc = args
            if desc[:1] == ["func"]:
                export_refs[export[1:-1]] = desc[1]
        elif kind == "func":
            idx = next_func_idx
            next_func_idx += 1
            if name:
                func_names[name] = idx
            if imported:
                continue
            end = 0
            while end < len(args) and isinstance(args[end], list) and args[end][0] in (
                "type", "param", "result", "local", "export",
            ):
                end += 1
            header = args[:end]
            params = valtypes(header, "param")
            results = valtypes(header, "result")
            for clause in header:
                if clause[0] == "export":
                    export_refs[clause[1][1:-1]] = str(idx)
                if clause[0] == "type":
                    ref = clause[1]
                    tidx = resolve_ref("type", ref, type_names)
                    if tidx not in types:
                        raise ValueError(f"unknown function type: {ref}")
                    ty = types[tidx]
                    if not params and not results:
                        params, results = ty.params, ty.results
                    elif (params, results) != (ty.params, ty.results):
                        raise ValueError(f"inconsistent signature for function {idx}")
            funcs[idx] = WasmFunc(idx, name, params, results, valtypes(header, "local"), args[end:])
        elif kind == "@producers":
            for key, tool, version in args:
                if key == "processed-by":
                    producer = f"{tool[1:-1]} {version[1:-1]}"
    if data and memory is None:
        raise ValueError("active data segments require a memory")
    exports = {name: resolve_ref("function", ref, func_names) for name, ref in export_refs.items()}
    return WasmModule(
        types=types,
        func_names=func_names,
        global_names=global_names,
        exports=exports,
        funcs=funcs,
        producer=producer,
        globals=globals_,
        data=data,
        memory=memory,
    )


def resolve_ref(kind: str, ref: str, names: dict[str, int]) -> int:
    if ref.startswith("$"):
        if ref not in names:
            raise ValueError(f"unknown {kind} reference: {ref}")
        return names[ref]
    return int(ref)


def format_memarg(op: str, rest: str) -> str:
    offset = 0
    align = NATURAL_ALIGN[op]
    for tok in rest.split():
        if tok.startswith("offset="):
            offset = int(tok.split("=", 1)[1], 0)
        elif tok.startswith("align="):
            align = int(tok.split("=", 1)[1], 0)
        else:
            raise ValueError(f"unexpected memory argument token in '{op} {rest}': {tok}")
    if align <= 0 or (align & (align - 1)) != 0:
        raise ValueError(f"non-power-of-two alignment {align} in '{op} {rest}'")
    if align > NATURAL_ALIGN[op]:
        raise ValueError(f"alignment exceeds natural width in '{op} {rest}'")
    if not 0 <= offset < 2**32:
        raise ValueError(f"memory offset out of range in '{op} {rest}'")
    exp = int(math.log2(align))
    return f"{op} offset={offset} align=2**{exp}"


def parse_block_type(rest: str) -> tuple[str, int | None]:
    """A block type as `@wasm.code_of_wat` reads it, and the module type
    index it refers to (for `(type N)`, a block with parameters)."""
    rest = rest.strip()
    if not rest:
        return "", None
    m = re.fullmatch(r"\(result\s+(i32|i64|v128)\)", rest)
    if m:
        return f" (result {m.group(1)})", None
    m = re.fullmatch(
        r"\(type\s+(\d+)\)(?:\s+\(param(?:\s+(?:i32|i64|v128))*\))*(?:\s+\(result(?:\s+(?:i32|i64|v128))*\))*",
        rest,
    )
    if m:
        return f" (type {m.group(1)})", int(m.group(1))
    raise ValueError(f"unsupported block type for CertiMoon code_of_wat: {rest!r}")


def normalize_body(
    func: WasmFunc,
    module: WasmModule,
) -> tuple[str, list[int], list[int]]:
    """Normalize a function body into CertiMoon `@wasm.code_of_wat` text and
    collect the called original indices and the block types' type indices."""
    out: list[str] = []
    labels: list[str | None] = []
    callees: list[int] = []
    type_refs: list[int] = []
    indent = 0

    body = deque(func.body)
    while body:
        op = body.popleft()
        if not isinstance(op, str):
            raise ValueError(f"unsupported folded instruction in func {func.index}: {op!r}")
        if op in INDEX_OPS or op in ("i32.const", "i64.const"):
            if not body or not isinstance(body[0], str):
                raise ValueError(f"missing operand for {op} in func {func.index}")
            rest = body.popleft()

        if op in ("block", "loop", "if"):
            labels.append(body.popleft() if body and is_name(body[0]) else None)
            clauses = []
            while body and isinstance(body[0], list):
                clause = body.popleft()
                if not all(isinstance(t, str) for t in clause):
                    raise ValueError(f"unsupported block type: {clause!r}")
                clauses.append("(" + " ".join(clause) + ")")
            bt, tref = parse_block_type(" ".join(clauses))
            if tref is not None:
                type_refs.append(tref)
            out.append("  " * indent + op + bt)
            indent += 1
            continue

        if op == "else":
            if indent == 0:
                raise ValueError(f"unmatched 'else' in func {func.index}")
            out.append("  " * (indent - 1) + "else")
            continue

        if op == "end":
            if not labels or indent == 0:
                raise ValueError(f"unbalanced 'end' in func {func.index}")
            labels.pop()
            indent -= 1
            # Omit redundant empty `else` right before `end`.
            if out and out[-1].strip() == "else":
                out.pop()
            out.append("  " * indent + "end")
            continue

        if op in ("i32.const", "i64.const"):
            bits = 32 if op == "i32.const" else 64
            val = integer_bits(rest, bits)
            out.append("  " * indent + f"{op} {val}")
            continue

        if op == "v128.const":
            shape = body.popleft() if body else None
            widths = {"i8x16": 8, "i16x8": 16, "i32x4": 32, "i64x2": 64}
            if not isinstance(shape, str) or shape not in widths:
                raise ValueError(f"unsupported v128.const shape: {shape!r}")
            bits = widths[shape]
            vector = 0
            for i in range(128 // bits):
                if not body or not isinstance(body[0], str):
                    raise ValueError("missing v128.const lane")
                vector |= integer_bits(body.popleft(), bits) << (i * bits)
            lanes = " ".join(f"0x{(vector >> i) & 0xffffffff:08x}" for i in range(0, 128, 32))
            out.append("  " * indent + f"v128.const i32x4 {lanes}")
            continue

        if op == "i32x4.extract_lane":
            if not body or not isinstance(body[0], str):
                raise ValueError(f"missing lane for {op}")
            lane = int(body.popleft(), 0)
            if lane not in range(4):
                raise ValueError(f"invalid lane for {op}: {lane}")
            out.append("  " * indent + f"{op} {lane}")
            continue

        if op in NATURAL_ALIGN:
            args = []
            while body and isinstance(body[0], str) and body[0].startswith(("offset=", "align=")):
                args.append(body.popleft())
            out.append("  " * indent + format_memarg(op, " ".join(args)))
            continue

        if op in ("br", "br_if"):
            if rest.startswith("$"):
                if rest not in labels:
                    raise ValueError(f"unknown branch label {rest} in func {func.index}")
                depth = labels[::-1].index(rest)
                out.append("  " * indent + f"{op} {depth}")
            else:
                out.append("  " * indent + f"{op} {int(rest)}")
            continue

        if op == "call":
            target = resolve_ref("function", rest, module.func_names)
            callees.append(target)
            out.append("  " * indent + f"call {target}")
            continue

        if op in ("global.get", "global.set"):
            idx = resolve_ref("global", rest, module.global_names)
            out.append("  " * indent + f"{op} {idx}")
            continue

        if op in INDEX_OPS:
            if rest.startswith("$"):
                raise ValueError(f"named local operand unsupported: {op} {rest}")
            out.append("  " * indent + f"{op} {int(rest)}")
            continue

        # wasm-tools omits the default memory. Accept explicit indices
        # only when the complete immediate names memory zero throughout.
        if op in ("memory.copy", "memory.fill"):
            indices = []
            while body and isinstance(body[0], str) and re.fullmatch(r"[$+\-0-9].*", body[0]):
                indices.append(body.popleft())
            expected = ["0", "0"] if op == "memory.copy" else ["0"]
            if indices and indices != expected:
                raise ValueError(f"unsupported memory indices for {op}: {indices}")

        if op in SUPPORTED_PLAIN:
            out.append("  " * indent + op)
            continue

        raise ValueError(
            f"unsupported Wasm instruction in func {func.index}: {op!r}"
        )

    if indent != 0 or labels:
        raise ValueError(f"unclosed block/loop/if in func {func.index}")

    return "\n".join(out), callees, type_refs


def extract_export_closure(
    wat: str | WasmModule,
    export_name: str | list[str],
) -> tuple[list[ExtractedFunc], int, str | None, list[WasmType]]:
    """Return the union, first root's dense ordinal, producer and block types."""
    module = parse_module_wat(wat) if isinstance(wat, str) else wat
    exports, funcs, types = module.exports, module.funcs, module.types
    names = [export_name] if isinstance(export_name, str) else export_name
    if not names:
        raise ValueError("at least one export required")
    for name in names:
        if name not in exports:
            available = ", ".join(sorted(exports)) or "(none)"
            raise ValueError(f"export {name!r} not found in module; available exports: {available}")
        if exports[name] not in funcs:
            raise ValueError(
                f"exported function {name!r} (index {exports[name]}) is imported, not defined"
            )
    root_idx = exports[names[0]]
    # Compute a union once. Preserve call order and repeated call sites.
    bodies: dict[int, str] = {}
    edges: dict[int, tuple[int, ...]] = {}
    used_types: set[int] = set()
    stack = [exports[name] for name in names]
    while stack:
        cur = stack.pop()
        if cur in bodies:
            continue
        if cur not in funcs:
            raise ValueError(
                f"function index {cur} called from {export_name!r} is imported (host/external calls unsupported)"
            )
        fn = funcs[cur]
        for t in fn.params + fn.results + fn.locals:
            if t not in ("i32", "i64", "v128"):
                raise ValueError(
                    f"unsupported value type {t!r} in func {cur} (only i32/i64/v128 supported)"
                )
        bodies[cur], callees, type_refs = normalize_body(fn, module)
        edges[cur] = tuple(callees)
        stack.extend(callees)
        used_types.update(type_refs)

    ordered = sorted(bodies)
    extracted = [
        ExtractedFunc(
            new_index=i,
            orig_index=orig,
            exports=tuple(name for name, index in exports.items() if index == orig),
            callees=edges[orig],
            params=funcs[orig].params,
            results=funcs[orig].results,
            locals=funcs[orig].locals,
            wat=bodies[orig],
        )
        for i, orig in enumerate(ordered)
    ]

    # Block types refer to the module's type section by index: keep the
    # types up to the largest used, so an instance's inst_types can list them.
    block_types: list[WasmType] = []
    if used_types:
        for tidx in range(max(used_types) + 1):
            if tidx not in types:
                raise ValueError(f"block type index {tidx} not in the type section")
            ty = types[tidx]
            for t in ty.params + ty.results:
                if t not in ("i32", "i64", "v128"):
                    raise ValueError(f"unsupported value type {t!r} in type {tidx}")
            block_types.append(ty)

    return extracted, ordered.index(root_idx), module.producer, block_types


def parse_wat_string_literals(text: str) -> bytes:
    """Decode one or more WAT double-quoted string literals into raw bytes."""
    out = bytearray()
    i = 0
    n = len(text)
    found = False
    while i < n:
        while i < n and text[i].isspace():
            i += 1
        if i >= n:
            break
        if text[i] != '"':
            raise ValueError(f"expected '\"' in WAT data string at {text[i:]!r}")
        found = True
        i += 1
        while i < n and text[i] != '"':
            ch = text[i]
            if ch != "\\":
                out.extend(ch.encode("utf-8"))
                i += 1
                continue
            i += 1
            if i >= n:
                raise ValueError("unterminated escape in WAT string")
            esc = text[i]
            if esc == "t":
                out.append(0x09)
                i += 1
            elif esc == "n":
                out.append(0x0A)
                i += 1
            elif esc == "r":
                out.append(0x0D)
                i += 1
            elif esc == '"':
                out.append(0x22)
                i += 1
            elif esc == "'":
                out.append(0x27)
                i += 1
            elif esc == "\\":
                out.append(0x5C)
                i += 1
            elif esc == "u" and i + 1 < n and text[i + 1] == "{":
                end = text.index("}", i + 2)
                cp = int(text[i + 2 : end], 16)
                out.extend(chr(cp).encode("utf-8"))
                i = end + 1
            elif i + 1 < n and all(c in "0123456789abcdefABCDEF" for c in text[i : i + 2]):
                out.append(int(text[i : i + 2], 16))
                i += 2
            else:
                raise ValueError(f"unsupported WAT string escape: \\{esc}")
        if i >= n or text[i] != '"':
            raise ValueError("unterminated WAT string literal")
        i += 1
    if not found:
        raise ValueError("empty WAT data string")
    return bytes(out)


def parse_globals_and_data(
    wat: str,
) -> tuple[dict[int, WasmGlobal], list[WasmDataSegment]]:
    """Read indexed globals and active data independently of an export."""
    module = parse_module_wat(wat)
    return {g.index: g for g in module.globals}, module.data


def extract_globals_and_data(
    wat: str | WasmModule,
    funcs: list[ExtractedFunc],
) -> tuple[list[WasmGlobal], list[WasmDataSegment]]:
    """Include the whole initial state, even when no global is referenced."""
    module = parse_module_wat(wat) if isinstance(wat, str) else wat
    for fn in funcs:
        for operand in re.findall(r"global\.(?:get|set) (\d+)", fn.wat):
            if int(operand) >= len(module.globals):
                raise ValueError(f"global index {operand} not found")
    return module.globals, module.data


def render_moonbit_code(
    funcs: list[ExtractedFunc],
    export_index: int,
    export_name: str,
    prefix: str,
    wasm_rel: str,
    producer: str | None,
    block_types: list[WasmType] | None = None,
    globals_: list[WasmGlobal] | None = None,
    data_segs: list[WasmDataSegment] | None = None,
    memory: WasmMemory | None = None,
    artifact_sha256: str | None = None,
    tools_version: str | None = None,
) -> str:
    def str_arr(items: tuple[str, ...]) -> str:
        if not items:
            return "[]"
        return json.dumps(items, ensure_ascii=False)

    def i32_literal(n: int) -> str:
        # MoonBit accepts the entire 32-bit range as hexadecimal Int literals.
        return str(n) if n < 2**31 else hex(n)

    lines = [
        f"// Generated by tools/extract_wasm_export.py from {wasm_rel}",
        f'// Export: "{export_name}" (closure index {export_index})',
    ]
    if artifact_sha256:
        lines.append(f"// SHA-256: {artifact_sha256}")
    if producer:
        lines.append(f"// Producer: {producer}")
    if tools_version:
        lines.append(f"// Validated and printed by {tools_version}")
    lines.extend(
        [
            "// Do not edit by hand; regenerate with tools/extract_wasm_export.py --write.",
            "",
            "///|",
            f"let {prefix}_export_name : String = {json.dumps(export_name, ensure_ascii=False)}",
            "",
            "///|",
            f"let {prefix}_export_index : Int = {funcs[export_index].orig_index}",
            "",
            "// Original module indices in closure order. Calls use these indices.",
            "///|",
            f"let {prefix}_func_indices : Array[Int] = {[fn.orig_index for fn in funcs]}",
            "",
        ]
    )

    if memory is not None:
        maximum = "None" if memory.maximum is None else f"Some({memory.maximum})"
        lines.extend([
            "// Memory limits in 64 KiB pages",
            "///|",
            f"let {prefix}_memory_min : Int = {memory.minimum}",
            "",
            "///|",
            f"let {prefix}_memory_max : Int? = {maximum}",
            "",
        ])

    if block_types:
        lines.append("// The module's types 0..k (block types `(type N)` index them)")
        lines.append("///|")
        lines.append(
            f"let {prefix}_type_params : Array[Array[String]] = ["
            + ", ".join(str_arr(t.params) for t in block_types)
            + "]"
        )
        lines.append("")
        lines.append("///|")
        lines.append(
            f"let {prefix}_type_results : Array[Array[String]] = ["
            + ", ".join(str_arr(t.results) for t in block_types)
            + "]"
        )
        lines.append("")

    if globals_:
        types = tuple(g.valtype for g in globals_)
        mutable = ", ".join("true" if g.mutable else "false" for g in globals_)
        if "i64" in types:
            width = "UInt64"
            inits = ", ".join(f"{g.init}UL" for g in globals_)
        else:
            width = "Int"
            inits = ", ".join(i32_literal(g.init) for g in globals_)
        lines.extend([
            "// All globals in module order",
            "///|",
            f"let {prefix}_global_types : Array[String] = {str_arr(types)}",
            "",
            "///|",
            f"let {prefix}_global_mutable : Array[Bool] = [{mutable}]",
            "",
            "///|",
            f"let {prefix}_global_inits : Array[{width}] = [{inits}]",
            "",
        ])

    if data_segs:
        for seg in data_segs:
            lines.append(
                f"// Active data segment {seg.index} (offset {seg.offset}, {len(seg.data)} bytes)"
            )
            lines.append("///|")
            lines.append(f"let {prefix}_data_{seg.index}_offset : Int = {i32_literal(seg.offset)}")
            lines.append("")
            lines.append("///|")
            lines.append(f"let {prefix}_data_{seg.index}_bytes : Array[Int] = [")
            for start in range(0, len(seg.data), 16):
                chunk = ", ".join(str(b) for b in seg.data[start : start + 16])
                lines.append(f"  {chunk},")
            lines.append("]")
            lines.append("")

    for fn in funcs:
        tag = f"{prefix}_func_{fn.new_index}"
        exp_comment = "".join(f' (export {json.dumps(name)})' for name in fn.exports)
        lines.append(
            f"// Function {fn.new_index} (original index {fn.orig_index}){exp_comment}"
        )
        lines.append("///|")
        lines.append(f"let {tag}_params : Array[String] = {str_arr(fn.params)}")
        lines.append("")
        lines.append("///|")
        lines.append(f"let {tag}_results : Array[String] = {str_arr(fn.results)}")
        lines.append("")
        lines.append("///|")
        lines.append(f"let {tag}_locals : Array[String] = {str_arr(fn.locals)}")
        lines.append("")
        lines.append("///|")
        lines.append(f"let {tag}_wat : String =" + ("" if fn.wat else ' ""'))
        for wline in fn.wat.splitlines():
            lines.append(f"  #|{wline}")
        lines.append("")

    # A typed manifest references the generated bodies and module state above.
    # Ordinals are local slots. The export index and call edges are Wasm indices.
    stem = "".join(part.capitalize() for part in prefix.split("_"))
    memory_limits = f"Some(({prefix}_memory_min, {prefix}_memory_max))" if memory else "None"
    segments = ", ".join(
        f"({prefix}_data_{s.index}_offset, {prefix}_data_{s.index}_bytes)" for s in data_segs or ()
    )
    globals_manifest = ", ".join(
        f"({prefix}_global_types[{g.index}], {prefix}_global_mutable[{g.index}], {g.init}UL)"
        for g in globals_ or ()
    )
    lines.extend([
        "///|", f"priv struct {stem}Function {{",
        "  ordinal : Int", "  index : Int", "  exports : Array[String]",
        "  params : Array[String]", "  results : Array[String]", "  locals : Array[String]",
        "  callees : Array[Int]", "  wat : String", "}", "",
        "///|", f"priv struct {stem}Closure {{",
        f"  functions : Array[{stem}Function]", "  memory : (Int, Int?)?",
        "  globals : Array[(String, Bool, UInt64)]", "  data : Array[(Int, Array[Int])]",
        "  sha256 : String", "  producer : String", "  tools : String", "}", "",
        "///|", f"let {prefix}_manifest : {stem}Closure = {{", "  functions: [",
    ])
    for fn in funcs:
        tag = f"{prefix}_func_{fn.new_index}"
        lines.extend([
            "    {",
            f"      ordinal: {fn.new_index}, index: {prefix}_func_indices[{fn.new_index}],",
            f"      exports: {str_arr(fn.exports)}, callees: {list(fn.callees)},",
            f"      params: {tag}_params, results: {tag}_results,",
            f"      locals: {tag}_locals, wat: {tag}_wat,",
            "    },",
        ])
    lines.extend([
        "  ],", f"  memory: {memory_limits},", f"  globals: [{globals_manifest}],",
        f"  data: [{segments}],", f"  sha256: {json.dumps(artifact_sha256 or '')},",
        f"  producer: {json.dumps(producer or '')},", f"  tools: {json.dumps(tools_version or '')},",
        "}", "",
    ])
    return "\n".join(lines)


def native_arguments(md: str, start: int) -> list[str]:
    """Split Func_native arguments at top-level commas, including wrapped lists."""
    args = []
    closing = [")"]
    for i in range(start, len(md)):
        ch = md[i]
        if ch in "([":
            closing.append(")" if ch == "(" else "]")
        elif ch in ")]" and ch != closing[-1]:
            break
        elif (ch == "," or ch == ")") and len(closing) == 1:
            args.append(re.sub(r"\s+", "", md[start:i]))
            if ch == ")":
                if len(args) == 4:
                    return args
                break
            start = i + 1
        elif ch in ")]":
            closing.pop()
    raise ValueError("malformed Func_native declaration in theory snapshot")


def check_theory_signatures(md: str, programs: dict[str, ExtractedFunc]) -> None:
    """Check every occurrence, including repeated assumptions in closed theorems."""

    def type_list(types: tuple[str, ...]) -> str:
        if not types:
            return "NIL"
        return "[" + ",".join("T_vec(T_v128)" if t == "v128" else f"T_num(T_{t})" for t in types) + "]"

    native = re.compile(
        r"(?:EL\s*\(\s*sfunc_ind\s*\(\s*\w+\s*,\s*(\d+)\s*\)\s*,\s*\w+\s*\)\s*==\s*)?"
        r"\bFunc_native\s*\("
    )
    seen = set()
    for match in native.finditer(md):
        _, signature, locals_, prog = native_arguments(md, match.end())
        if prog not in programs:
            continue  # other closures in the same listing
        fn = programs[prog]
        seen.add(prog)
        if match[1] is not None and int(match[1]) != fn.orig_index:
            raise ValueError(f"theory function index drift for {prog}: expected {fn.orig_index}")
        expected = f"Tf({type_list(fn.params)},{type_list(fn.results)})"
        for kind, listed, actual in (
            ("signature", signature, expected),
            ("locals", locals_, type_list(fn.locals)),
        ):
            listed = listed.replace("(NIL:List[Valtype])", "NIL").replace("[]", "NIL")
            if listed != actual:
                raise ValueError(f"theory {kind} drift for {prog}: {listed} != {actual}")

    # Some listings contain only programs. Once native functions are listed,
    # a missing declaration must not silently turn off its signature check.
    if seen and seen != programs.keys():
        missing = ", ".join(sorted(programs.keys() - seen))
        raise ValueError(f"missing Func_native declaration for {missing}")


def check_theory_programs(
    theory_path: Path,
    funcs: list[ExtractedFunc],
    program_names: list[str],
) -> None:
    if len(program_names) != len(funcs):
        raise ValueError(
            f"--theory-programs count ({len(program_names)}) must match extracted function count ({len(funcs)})"
        )
    if len(set(program_names)) != len(program_names):
        raise ValueError("--theory-programs must name distinct programs")
    md = theory_path.read_text(encoding="utf-8")
    check_theory_signatures(md, dict(zip(program_names, funcs)))
    for fn, prog in zip(funcs, program_names):
        marker = f"program `{prog}`"
        if marker not in md:
            raise ValueError(f"{marker} not found in {theory_path}")
        start = md.index("```", md.index(marker)) + 3
        # Skip optional language fence and newline.
        nl = md.index("\n", start)
        end = md.index("```", nl + 1)
        listed = md[nl + 1 : end].rstrip("\n")
        listed_lines = listed.splitlines()
        if listed_lines and listed_lines[0].strip() == f"{prog} ==":
            listed = textwrap.dedent("\n".join(listed_lines[1:]))
        if listed != fn.wat:
            diff = "\n".join(
                difflib.unified_diff(
                    listed.splitlines(),
                    fn.wat.splitlines(),
                    fromfile=f"{theory_path}:{prog}",
                    tofile=f"wasm:func_{fn.new_index}",
                    lineterm="",
                )
            )
            raise ValueError(f"theory snapshot drift for {prog}:\n{diff}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", required=True, help="Path to compiled .wasm or .wat file")
    parser.add_argument("--export", required=True, action="append",
                        help="Exported function name, repeat for a closure union")
    parser.add_argument("--prefix", required=True, help="Identifier prefix for generated MoonBit bindings")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", help="Write generated MoonBit test file")
    mode.add_argument("--check", help="Check generated MoonBit test file matches the .wasm binary")
    parser.add_argument(
        "--ignore-metadata",
        action="store_true",
        help="With --check, ignore build-environment metadata (sha256, producer, tools) while checking all Wasm code/state verbatim",
    )
    parser.add_argument("--theory", help="Optional theory.md snapshot to verify program blocks against")
    parser.add_argument(
        "--theory-programs",
        help="Comma-separated CertiMoon program names matching closure functions 0..k-1",
    )
    args = parser.parse_args(argv)
    try:
        return run(args)
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1


_METADATA_PATTERNS = (
    (re.compile(r"^(// SHA-256: ).*$", re.MULTILINE), r"\1<ignored>"),
    (re.compile(r"^(// Producer: ).*$", re.MULTILINE), r"\1<ignored>"),
    (re.compile(r"^(// Validated and printed by ).*$", re.MULTILINE), r"\1<ignored>"),
    (re.compile(r'^(  sha256: )"[^"]*",?$', re.MULTILINE), r'\1"<ignored>",'),
    (re.compile(r'^(  producer: )"[^"]*",?$', re.MULTILINE), r'\1"<ignored>",'),
    (re.compile(r'^(  tools: )"[^"]*",?$', re.MULTILINE), r'\1"<ignored>",'),
)


def normalize_metadata(text: str) -> str:
    for pattern, repl in _METADATA_PATTERNS:
        text = pattern.sub(repl, text)
    return text


def run(args: argparse.Namespace) -> int:
    wasm_path = Path(args.wasm)
    artifact = wasm_path.read_bytes()
    wasm_tools = find_wasm_tools()
    module = parse_module_wat(disassemble_wasm(wasm_path, artifact, wasm_tools))
    funcs, export_index, producer, block_types = extract_export_closure(module, args.export)
    globals_, data_segs = extract_globals_and_data(module, funcs)
    tools_version = None
    if wasm_tools:
        tools_version = subprocess.check_output([wasm_tools, "--version"], text=True).strip()

    try:
        wasm_rel = os.path.relpath(wasm_path.resolve(), Path.cwd().resolve())
    except ValueError:
        wasm_rel = str(wasm_path)

    rendered = render_moonbit_code(
        funcs=funcs,
        export_index=export_index,
        export_name=args.export[0],
        prefix=args.prefix,
        wasm_rel=wasm_rel,
        producer=producer,
        block_types=block_types,
        globals_=globals_,
        data_segs=data_segs,
        memory=module.memory,
        artifact_sha256=hashlib.sha256(artifact).hexdigest(),
        tools_version=tools_version,
    )

    if args.theory:
        if not args.theory_programs:
            print("error: --theory requires --theory-programs", file=sys.stderr)
            return 1
        prog_names = [p.strip() for p in args.theory_programs.split(",") if p.strip()]
        check_theory_programs(Path(args.theory), funcs, prog_names)

    if args.write:
        out_path = Path(args.write)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8")
        print(
            f"wrote {out_path} ({len(funcs)} function(s), exports {args.export}, entry index {funcs[export_index].orig_index})"
        )
        return 0

    check_path = Path(args.check)
    if not check_path.exists():
        print(f"error: {check_path} does not exist", file=sys.stderr)
        return 1
    actual = check_path.read_text(encoding="utf-8")
    expected_cmp = normalize_metadata(rendered) if args.ignore_metadata else rendered
    actual_cmp = normalize_metadata(actual) if args.ignore_metadata else actual
    if actual_cmp != expected_cmp:
        diff = "\n".join(
            difflib.unified_diff(
                actual_cmp.splitlines(),
                expected_cmp.splitlines(),
                fromfile=str(check_path),
                tofile=f"extracted:{wasm_rel}",
                lineterm="",
            )
        )
        print(f"error: {check_path} is out of sync with {wasm_rel}:\n{diff}", file=sys.stderr)
        return 1

    print(
        f"ok: {check_path} matches {wasm_rel} ({len(funcs)} function(s), exports {args.export}, entry index {funcs[export_index].orig_index})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
