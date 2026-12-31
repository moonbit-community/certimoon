#!/usr/bin/env python3
"""Import source inline WAT without compiling MoonBit.

Each kernel is a single function over memory zero. wasm-tools assembles it
in isolation (including name resolution), strips the name section, validates
and prints flat instructions. Only the Adler update is emitted for proof.
The inventory pins the source of *every* classified declaration.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import textwrap

import extract_wasm_export as wasm

ROOT = Path(__file__).resolve().parents[1]
MODULE = "moonbit-community/zlib.wasm"
ADLER = MODULE + "/raw/adler32::adler32_update"
GENERATED = Path("zlibproof/adler/adler_source_wat.mbt")
INVENTORY = Path("tools/inline_wat_inventory.txt")

# Promotion to a proof requires an explicit entry and a renderer. Never infer
# membership from the declarations found by discovery, even in --write mode.
PENDING = {
    "gzip/internal/kernel": "consumed fixed header_count header_end preflight terminated trailer",
    "internal/zlib_kernel": "check_dict header trailer",
    "raw/adler32": "expected",
    "raw/crc32": "crc32_init_table_raw crc32_update_raw",
    "raw/deflate": """
        add_cl_leaf basic_block begin_frame block_size cl_order_size count_symbols
        emit_dynamic_block end_gzip end_view end_zlib history_ptr history_size
        merge_queues output_ptr prepare_header price_dynamic rle_encode_lengths
        sort_leaves source_ptr standard_scan trim_lengths validate_and_assign_codes validate_runs
    """,
    "raw/inflate": "inflate_raw publish",
    "raw/stream_decode": """
        build byte_at copy emit fast_loop fast_root field fill inflate_init put read scan_nul symbol width
    """,
    "raw/stream_encode": "address clear copy read write write16 write_be",
}
MANIFEST = {
    f"{MODULE}/{package}::{name}": "pending"
    for package, names in PENDING.items() for name in names.split()
}
MANIFEST[ADLER] = "imported"

# Scan independently of the supported header grammar so a new spelling
# cannot silently disappear. Ignore MoonBit line comments and literal lines.
EXTERN = re.compile(r'\bextern\s*"wasm"')
HEADER = re.compile(
    r'[ \t]*(?:pub\s+)?extern\s+"wasm"\s+fn\s+(\w+)\s*\(([^()]*)\)'
    r'\s*->\s*(Int32|Int|Unit)\s*=[ \t]*\n((?:[ \t]*#\|[^\n]*(?:\n|$))+)'
)
ARG = re.compile(r'\w+\s*:\s*(?:Int32|Int|Bytes|FixedArray\[Byte\])')


@dataclass(frozen=True)
class Source:
    path: Path
    declaration: str
    wat: str
    signature: wasm.WasmType


def discover(root: Path) -> dict[str, Source]:
    base = root / "zlib.wasm"
    if not re.search(rf'^name\s*=\s*"{re.escape(MODULE)}"\s*$', (base / "moon.mod").read_text(), re.M):
        raise ValueError("unexpected zlib.wasm module name")
    found = {}
    for path in sorted(base.rglob("*.mbt")):
        text = path.read_text()
        for marker in EXTERN.finditer(text):
            start = text.rfind("\n", 0, marker.start()) + 1
            prefix = text[start:marker.start()].strip()
            if prefix.startswith(("#|", "$|")) or "//" in prefix:
                continue
            match = HEADER.match(text, start)
            if not match or not (path.parent / "moon.pkg").is_file():
                raise ValueError(f"{path}: unsupported inline wasm declaration near {marker[0]}")
            if text[match.end():].lstrip().startswith(("$|", "#|", "+")):
                raise ValueError(f"{path}: unsupported continuation of inline wasm literal")
            name, params, result, lines = match.groups()
            package = path.parent.relative_to(base).as_posix()
            key = (MODULE if package == "." else f"{MODULE}/{package}") + "::" + name
            if key in found:
                raise ValueError(f"duplicate inline wasm symbol: {key}")
            args = params.strip().removesuffix(",").split(",") if params.strip() else []
            if any(not ARG.fullmatch(a.strip()) for a in args):
                raise ValueError(f"{key}: unsupported MoonBit parameters")
            sig = wasm.WasmType(("i32",) * len(args), () if result == "Unit" else ("i32",))
            body = "\n".join(line.split("#|", 1)[1] for line in lines.splitlines())
            found[key] = Source(path.relative_to(root), match[0], body, sig)
    return found


def normalize(src: Source, tool: str) -> tuple[wasm.WasmFunc, str]:
    # Check before assembly: no extra module fields, imports or implicit exports.
    wat = f"(module (memory 1)\n{src.wat}\n)"
    fields = wasm.module_fields(wat)
    if len(fields) != 2 or fields[1][0] != "func" or any(
        isinstance(item, list) and item[0] in ("import", "export", "type")
        for item in fields[1] if item
    ):
        raise ValueError("expected one standalone inline function")
    binary = subprocess.run([tool, "strip", "--all", "-"], input=wat.encode(), capture_output=True)
    if binary.returncode:
        raise ValueError(binary.stderr.decode(errors="replace").strip())
    module = wasm.parse_module_wat(wasm.disassemble_wasm(src.path, binary.stdout, tool))
    func = module.funcs[0]
    if wasm.WasmType(func.params, func.results) != src.signature:
        raise ValueError("MoonBit/WAT signature mismatch")
    if set(func.locals) - {"i32", "i64", "v128"}:
        raise ValueError("unsupported local type")
    body, calls, types = wasm.normalize_body(func, module)
    if calls or types:
        raise ValueError("inline calls and indexed block types are unsupported")
    return func, body


def render(func: wasm.WasmFunc, body: str) -> str:
    lines = ["// Generated by tools/inline_wat.py --write. Do not edit.", f"// {ADLER}"]
    for field in ("params", "results", "locals"):
        types = json.dumps(getattr(func, field))
        prefix = f"let source_{field} : Array[String] = "
        if len(prefix + types) > 88:
            items = textwrap.fill(
                types[1:-1] + ",", width=88, initial_indent="  ", subsequent_indent="  "
            )
            types = f"[\n{items}\n]"
        lines += ["", "///|", prefix + types]
    lines += ["", "///|", "let source_wat : String ="]
    lines.extend("  #|" + line for line in body.splitlines())
    return "\n".join(lines) + "\n"


def outputs(root: Path) -> dict[Path, str]:
    sources = discover(root)
    unknown = sources.keys() - MANIFEST.keys()
    missing = MANIFEST.keys() - sources.keys()
    if unknown or missing:
        raise ValueError(f"unclassified kernels: {sorted(unknown)}, missing kernels: {sorted(missing)}")
    tool = wasm.find_wasm_tools()
    if not tool:
        raise RuntimeError("wasm-tools is required to import inline WAT")
    inventory = ["# Generated by tools/inline_wat.py --write. Status, symbol, source, declaration SHA-256"]
    files = {}
    for key, src in sorted(sources.items()):
        try:
            func, body = normalize(src, tool)
        except ValueError as exc:
            raise ValueError(f"{src.path}: {key}: {exc}") from exc
        digest = hashlib.sha256(src.declaration.encode()).hexdigest()
        inventory.append(f"{MANIFEST[key]} {key} {src.path} {digest}")
        if key == ADLER:
            files[GENERATED] = render(func, body)
    files[INVENTORY] = "\n".join(inventory) + "\n"
    return files


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        stale = []
        for relative, content in outputs(ROOT).items():
            path = ROOT / relative
            if args.write:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(content.encode())
            elif not path.exists() or path.read_bytes() != content.encode():
                stale.append(str(relative))
        if stale:
            raise ValueError(f"stale {', '.join(stale)}. Run python3 -B tools/inline_wat.py --write")
    except (ValueError, RuntimeError, OSError) as exc:
        print(f"inline_wat: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
