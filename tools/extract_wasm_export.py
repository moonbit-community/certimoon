#!/usr/bin/env python3
"""Extract an exported WebAssembly function and its local call closure from a
compiled .wasm (or .wat) module into CertiMoon's `@wasm.code_of_wat` format.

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
        --theory binverify/bsearch/__snapshot__/theory.md
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import difflib
import math
import textwrap
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

NATURAL_ALIGN = {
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
    raw_lines: tuple[str, ...]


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
    export_name: str | None
    params: tuple[str, ...]
    results: tuple[str, ...]
    locals: tuple[str, ...]
    wat: str


def find_wasm_tools() -> str:
    found = shutil.which("wasm-tools")
    if found:
        return found
    cargo_candidate = Path.home() / ".cargo" / "bin" / "wasm-tools"
    if cargo_candidate.exists():
        return str(cargo_candidate)
    raise RuntimeError("wasm-tools not found in PATH or ~/.cargo/bin")


def disassemble_wasm(path: Path) -> str:
    if path.suffix == ".wat":
        return path.read_text(encoding="utf-8")
    wasm_tools = find_wasm_tools()
    res = subprocess.run(
        [wasm_tools, "print", str(path)],
        check=True,
        capture_output=True,
        text=True,
    )
    return res.stdout


def strip_comments(line: str) -> str:
    line = re.sub(r";;.*", "", line)
    line = re.sub(r"\(;.*?;?\)", "", line)
    return line.strip()


def parse_sexp_clauses(header: str) -> list[tuple[str, list[str]]]:
    """Extract top-level `(kind arg1 arg2 ...)` clauses inside a type or func header."""
    clauses: list[tuple[str, list[str]]] = []
    for kind, body in re.findall(r"\((param|result|local|type)\s+([^()]*)\)", header):
        tokens = [tok for tok in body.split() if tok]
        clauses.append((kind, tokens))
    return clauses


def parse_module_wat(
    wat: str,
) -> tuple[
    dict[int, WasmType],
    dict[str, int],
    dict[str, int],
    dict[int, WasmFunc],
    str | None,
]:
    """Parse canonical `wasm-tools print` WAT into types, exports, and defined functions."""
    types: dict[int, WasmType] = {}
    type_names: dict[str, int] = {}
    exports: dict[str, int] = {}
    func_names: dict[str, int] = {}
    funcs: dict[int, WasmFunc] = {}
    imported_func_count = 0
    producer: str | None = None

    lines = wat.splitlines()
    i = 0
    next_type_idx = 0
    next_func_idx = 0
    while i < len(lines):
        raw = lines[i]
        stripped = raw.strip()

        prod_match = re.search(r'\(processed-by\s+"([^"]+)"\s+"([^"]+)"\)', stripped)
        if prod_match:
            producer = f"{prod_match.group(1)} {prod_match.group(2)}"

        if stripped.startswith("(type "):
            name_m = re.match(r'\(type\s+(\$"[^"]+"|\$[^\s()]+)', stripped)
            idx_m = re.search(r"\(;(\d+);\)", stripped)
            tidx = int(idx_m.group(1)) if idx_m else next_type_idx
            next_type_idx = max(next_type_idx, tidx + 1)
            if name_m:
                type_names[name_m.group(1)] = tidx
            params: list[str] = []
            results: list[str] = []
            for kind, toks in parse_sexp_clauses(stripped):
                vals = [t for t in toks if not t.startswith("$")]
                if kind == "param":
                    params.extend(vals)
                elif kind == "result":
                    results.extend(vals)
            types[tidx] = WasmType(tuple(params), tuple(results))
            i += 1
            continue

        if stripped.startswith("(import ") and "(func" in stripped:
            idx_m = re.search(r"\(;(\d+);\)", stripped)
            fidx = int(idx_m.group(1)) if idx_m else next_func_idx
            next_func_idx = max(next_func_idx, fidx + 1)
            imported_func_count += 1
            name_m = re.search(r'\(func\s+(\$"[^"]+"|\$[^\s()]+)', stripped)
            if name_m:
                func_names[name_m.group(1)] = fidx
            i += 1
            continue

        exp_m = re.match(
            r'\(export\s+"([^"]+)"\s+\(func\s+(\$"[^"]+"|\$[^\s()]+|\d+)\)\)',
            stripped,
        )
        if exp_m:
            exp_name, ref = exp_m.group(1), exp_m.group(2)
            if ref.startswith("$"):
                if ref not in func_names:
                    # Resolve after all functions are parsed if forward-referenced.
                    exports[exp_name] = -1  # placeholder resolved below
                else:
                    exports[exp_name] = func_names[ref]
            else:
                exports[exp_name] = int(ref)
            i += 1
            continue

        if stripped.startswith("(func "):
            idx_m = re.search(r"\(;(\d+);\)", stripped)
            fidx = int(idx_m.group(1)) if idx_m else next_func_idx
            next_func_idx = max(next_func_idx, fidx + 1)
            name_m = re.match(r'\(func\s+(\$"[^"]+"|\$[^\s()]+)', stripped)
            fname = name_m.group(1) if name_m else None
            if fname:
                func_names[fname] = fidx

            # Collect full function block until matching closing `)` at indentation level 2.
            func_indent = len(raw) - len(raw.lstrip(" "))
            header_lines = [stripped]
            body_lines: list[str] = []
            i += 1
            in_header = True
            while i < len(lines):
                cur = lines[i]
                cur_stripped = cur.strip()
                cur_indent = len(cur) - len(cur.lstrip(" "))
                if cur_stripped == ")" and cur_indent == func_indent:
                    i += 1
                    break
                if in_header and cur_stripped.startswith("(local "):
                    header_lines.append(cur_stripped)
                else:
                    in_header = False
                    body_lines.append(cur)
                i += 1

            header_text = " ".join(header_lines)
            params = []
            results = []
            locals_ = []
            type_ref: int | None = None
            for kind, toks in parse_sexp_clauses(header_text):
                if kind == "type" and toks:
                    tref = toks[0]
                    type_ref = type_names[tref] if tref.startswith("$") else int(tref)
                else:
                    vals = [t for t in toks if not t.startswith("$")]
                    if kind == "param":
                        params.extend(vals)
                    elif kind == "result":
                        results.extend(vals)
                    elif kind == "local":
                        locals_.extend(vals)
            if not params and not results and type_ref is not None and type_ref in types:
                params = list(types[type_ref].params)
                results = list(types[type_ref].results)

            funcs[fidx] = WasmFunc(
                index=fidx,
                name=fname,
                params=tuple(params),
                results=tuple(results),
                locals=tuple(locals_),
                raw_lines=tuple(body_lines),
            )
            continue

        i += 1

    # Second pass for forward-referenced named exports.
    for raw in lines:
        stripped = raw.strip()
        exp_m = re.match(
            r'\(export\s+"([^"]+)"\s+\(func\s+(\$"[^"]+"|\$[^\s()]+)\)\)',
            stripped,
        )
        if exp_m:
            exp_name, ref = exp_m.group(1), exp_m.group(2)
            if ref in func_names:
                exports[exp_name] = func_names[ref]

    return types, func_names, exports, funcs, producer


def resolve_func_ref(ref: str, func_names: dict[str, int]) -> int:
    if ref.startswith("$"):
        if ref not in func_names:
            raise ValueError(f"unknown function reference: {ref}")
        return func_names[ref]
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
    exp = int(math.log2(align))
    return f"{op} offset={offset} align=2**{exp}"


def parse_block_type(rest: str) -> tuple[str, int | None]:
    """A block type as `@wasm.code_of_wat` reads it, and the module type
    index it refers to (for `(type N)`, a block with parameters)."""
    rest = rest.strip()
    if not rest:
        return "", None
    m = re.fullmatch(r"\(result\s+(i32|i64)\)", rest)
    if m:
        return f" (result {m.group(1)})", None
    m = re.fullmatch(
        r"\(type\s+(\d+)\)(?:\s+\(param(?:\s+(?:i32|i64))*\))*(?:\s+\(result(?:\s+(?:i32|i64))*\))*",
        rest,
    )
    if m:
        return f" (type {m.group(1)})", int(m.group(1))
    raise ValueError(f"unsupported block type for CertiMoon code_of_wat: {rest!r}")


def normalize_body(
    func: WasmFunc,
    func_names: dict[str, int],
    index_map: dict[int, int],
) -> tuple[str, list[int], list[int]]:
    """Normalize a function body into CertiMoon `@wasm.code_of_wat` text and
    collect the called original indices and the block types' type indices."""
    out: list[str] = []
    labels: list[str | None] = []
    callees: list[int] = []
    type_refs: list[int] = []
    indent = 0

    for raw in func.raw_lines:
        line = strip_comments(raw)
        if not line:
            continue
        parts = line.split(None, 1)
        op = parts[0]
        rest = parts[1].strip() if len(parts) > 1 else ""

        if op in ("block", "loop", "if"):
            label_m = re.match(r'^(\$"[^"]+"|\$[^\s()]+)(?:\s+(.*))?$', rest)
            if label_m:
                labels.append(label_m.group(1))
                rest = (label_m.group(2) or "").strip()
            else:
                labels.append(None)
            bt, tref = parse_block_type(rest)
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
            val = int(rest, 0) % (1 << bits)
            out.append("  " * indent + f"{op} {val}")
            continue

        if op in NATURAL_ALIGN:
            out.append("  " * indent + format_memarg(op, rest))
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
            target = resolve_func_ref(rest, func_names)
            callees.append(target)
            mapped = index_map.get(target, target)
            out.append("  " * indent + f"call {mapped}")
            continue

        if op in INDEX_OPS:
            if rest.startswith("$"):
                raise ValueError(
                    f"named local/global operand unsupported without numeric index: {op} {rest}"
                )
            out.append("  " * indent + f"{op} {int(rest)}")
            continue

        if op in SUPPORTED_PLAIN and not rest:
            out.append("  " * indent + op)
            continue

        raise ValueError(
            f"unsupported Wasm instruction in func {func.index}: {line!r}"
        )

    if indent != 0 or labels:
        raise ValueError(f"unclosed block/loop/if in func {func.index}")

    return "\n".join(out), callees, type_refs


def extract_export_closure(
    wat: str,
    export_name: str,
) -> tuple[list[ExtractedFunc], int, str | None]:
    types, func_names, exports, funcs, producer = parse_module_wat(wat)
    if export_name not in exports:
        available = ", ".join(sorted(exports)) or "(none)"
        raise ValueError(
            f"export {export_name!r} not found in module; available exports: {available}"
        )
    root_idx = exports[export_name]
    if root_idx not in funcs:
        raise ValueError(
            f"exported function {export_name!r} (index {root_idx}) is imported, not defined"
        )

    # Discover transitive local call closure.
    visited: set[int] = set()
    stack = [root_idx]
    while stack:
        cur = stack.pop()
        if cur in visited:
            continue
        if cur not in funcs:
            raise ValueError(
                f"function index {cur} called from {export_name!r} is imported (host/external calls unsupported)"
            )
        visited.add(cur)
        _, callees, _ = normalize_body(funcs[cur], func_names, {})
        for callee in callees:
            if callee not in visited:
                stack.append(callee)

    ordered = sorted(visited)
    index_map = {orig: new for new, orig in enumerate(ordered)}

    extracted: list[ExtractedFunc] = []
    used_types: set[int] = set()
    for orig in ordered:
        fn = funcs[orig]
        for t in fn.params + fn.results + fn.locals:
            if t not in ("i32", "i64"):
                raise ValueError(
                    f"unsupported value type {t!r} in func {orig} (only i32/i64 supported)"
                )
        body_wat, _, type_refs = normalize_body(fn, func_names, index_map)
        used_types.update(type_refs)
        extracted.append(
            ExtractedFunc(
                new_index=index_map[orig],
                orig_index=orig,
                export_name=export_name if orig == root_idx else None,
                params=fn.params,
                results=fn.results,
                locals=fn.locals,
                wat=body_wat,
            )
        )

    # Block types refer to the module's type section by index: keep the
    # types up to the largest used, so an instance's inst_types can list them.
    block_types: list[WasmType] = []
    if used_types:
        for tidx in range(max(used_types) + 1):
            if tidx not in types:
                raise ValueError(f"block type index {tidx} not in the type section")
            ty = types[tidx]
            for t in ty.params + ty.results:
                if t not in ("i32", "i64"):
                    raise ValueError(f"unsupported value type {t!r} in type {tidx}")
            block_types.append(ty)

    return extracted, index_map[root_idx], producer, block_types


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
    """Parse constant-initialized globals and active i32-offset data segments from WAT."""
    globals_: dict[int, WasmGlobal] = {}
    data_segs: list[WasmDataSegment] = []
    next_glob_idx = 0
    next_data_idx = 0

    for raw in wat.splitlines():
        stripped = raw.strip()
        if stripped.startswith("(global "):
            idx_m = re.search(r"\(;(\d+);\)", stripped)
            gidx = int(idx_m.group(1)) if idx_m else next_glob_idx
            next_glob_idx = max(next_glob_idx, gidx + 1)
            gm = re.search(
                r"(?:\(mut\s+(i32|i64)\)|(i32|i64))\s+(?:\()?(i32|i64)\.const\s+(-?(?:0x[0-9a-fA-F]+|\d+))",
                stripped,
            )
            if gm:
                mutable = gm.group(1) is not None
                valtype = gm.group(1) or gm.group(2)
                bits = 32 if valtype == "i32" else 64
                init_val = int(gm.group(4), 0) % (1 << bits)
                globals_[gidx] = WasmGlobal(
                    index=gidx,
                    valtype=valtype,
                    mutable=mutable,
                    init=init_val,
                )
        elif stripped.startswith("(data "):
            idx_m = re.search(r"\(;(\d+);\)", stripped)
            didx = int(idx_m.group(1)) if idx_m else next_data_idx
            next_data_idx = max(next_data_idx, didx + 1)
            dm = re.match(
                r'\(data\s+(?:\(;(\d+);\)\s+)?(?:\$[^\s()]+\s+)?\(i32\.const\s+(-?(?:0x[0-9a-fA-F]+|\d+))\)\s+(.*)\)$',
                stripped,
            )
            if dm:
                offset = int(dm.group(2), 0) % (1 << 32)
                payload = parse_wat_string_literals(dm.group(3))
                data_segs.append(
                    WasmDataSegment(index=didx, offset=offset, data=payload)
                )

    return globals_, data_segs


def extract_globals_and_data(
    wat: str,
    funcs: list[ExtractedFunc],
) -> tuple[list[WasmGlobal], list[WasmDataSegment]]:
    """If the extracted function closure uses globals, return globals 0..max_used
    and active data segments from the module."""
    used_globals: set[int] = set()
    for fn in funcs:
        for line in fn.wat.splitlines():
            m = re.match(r"^\s*global\.(?:get|set)\s+(\d+)$", line)
            if m:
                used_globals.add(int(m.group(1)))
    if not used_globals:
        return [], []

    all_globals, data_segs = parse_globals_and_data(wat)
    selected_globals: list[WasmGlobal] = []
    for gidx in range(max(used_globals) + 1):
        if gidx not in all_globals:
            raise ValueError(f"global index {gidx} not found or has unsupported initializer")
        selected_globals.append(all_globals[gidx])
    return selected_globals, data_segs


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
) -> str:
    def str_arr(items: tuple[str, ...]) -> str:
        if not items:
            return "[]"
        return "[" + ", ".join(f'"{x}"' for x in items) + "]"

    lines = [
        f"// Generated by tools/extract_wasm_export.py from {wasm_rel}",
        f'// Export: "{export_name}" (closure index {export_index})',
    ]
    if producer:
        lines.append(f"// Producer: {producer}")
    lines.extend(
        [
            "// Do not edit by hand; regenerate with tools/extract_wasm_export.py --write.",
            "",
            "///|",
            f"let {prefix}_export_name : String = \"{export_name}\"",
            "",
            "///|",
            f"let {prefix}_export_index : Int = {export_index}",
            "",
        ]
    )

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
        lines.append("// The module's globals 0..k referenced by the closure")
        lines.append("///|")
        lines.append(
            f"let {prefix}_global_inits : Array[Int] = ["
            + ", ".join(str(g.init) for g in globals_)
            + "]"
        )
        lines.append("")

    if data_segs:
        for seg in data_segs:
            lines.append(
                f"// Active data segment {seg.index} (offset {seg.offset}, {len(seg.data)} bytes)"
            )
            lines.append("///|")
            lines.append(f"let {prefix}_data_{seg.index}_offset : Int = {seg.offset}")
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
        exp_comment = f' (export "{fn.export_name}")' if fn.export_name else ""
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
        lines.append(f"let {tag}_wat : String =")
        for wline in fn.wat.splitlines():
            lines.append(f"  #|{wline}")
        lines.append("")

    return "\n".join(lines)


def check_theory_programs(
    theory_path: Path,
    funcs: list[ExtractedFunc],
    program_names: list[str],
) -> None:
    if len(program_names) != len(funcs):
        raise ValueError(
            f"--theory-programs count ({len(program_names)}) must match extracted function count ({len(funcs)})"
        )
    md = theory_path.read_text(encoding="utf-8")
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
    parser.add_argument("--export", required=True, help="Exported Wasm function name")
    parser.add_argument("--prefix", required=True, help="Identifier prefix for generated MoonBit bindings")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", help="Write generated MoonBit test file")
    mode.add_argument("--check", help="Check generated MoonBit test file matches the .wasm binary")
    parser.add_argument("--theory", help="Optional theory.md snapshot to verify program blocks against")
    parser.add_argument(
        "--theory-programs",
        help="Comma-separated CertiMoon program names matching closure functions 0..k-1",
    )
    args = parser.parse_args(argv)

    wasm_path = Path(args.wasm)
    wat = disassemble_wasm(wasm_path)
    funcs, export_index, producer, block_types = extract_export_closure(wat, args.export)
    globals_, data_segs = extract_globals_and_data(wat, funcs)

    try:
        wasm_rel = os.path.relpath(wasm_path.resolve(), Path.cwd().resolve())
    except ValueError:
        wasm_rel = str(wasm_path)

    rendered = render_moonbit_code(
        funcs=funcs,
        export_index=export_index,
        export_name=args.export,
        prefix=args.prefix,
        wasm_rel=wasm_rel,
        producer=producer,
        block_types=block_types,
        globals_=globals_,
        data_segs=data_segs,
    )

    if args.write:
        out_path = Path(args.write)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8")
        print(
            f"wrote {out_path} ({len(funcs)} function(s), export '{args.export}' -> func {export_index})"
        )
        return 0

    check_path = Path(args.check)
    if not check_path.exists():
        print(f"error: {check_path} does not exist", file=sys.stderr)
        return 1
    actual = check_path.read_text(encoding="utf-8")
    if actual != rendered:
        diff = "\n".join(
            difflib.unified_diff(
                actual.splitlines(),
                rendered.splitlines(),
                fromfile=str(check_path),
                tofile=f"extracted:{wasm_rel}",
                lineterm="",
            )
        )
        print(f"error: {check_path} is out of sync with {wasm_rel}:\n{diff}", file=sys.stderr)
        return 1

    if args.theory:
        if not args.theory_programs:
            print("error: --theory requires --theory-programs", file=sys.stderr)
            return 1
        prog_names = [p.strip() for p in args.theory_programs.split(",") if p.strip()]
        check_theory_programs(Path(args.theory), funcs, prog_names)

    print(
        f"ok: {check_path} matches {wasm_rel} ({len(funcs)} function(s), export '{args.export}' -> func {export_index})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
