#!/usr/bin/env python3
"""Export explicit linear-memory JS ABI .wasm artifacts from verified release binaries.

MoonBit's release Wasm binaries keep linear memory private (`(memory 1)` with no
export). This tool appends `(export "memory" (memory 0))` to the export section
of each verified release binary while verifying that every non-export section
(types, functions, code, data, memories, etc.) is byte-for-byte identical.
"""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

from zlib_differential import expose_memory, read_u32

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "_build/wasm/release/build/moonbit-community/certimoon/binverify"
DEFAULT_OUT = ROOT / "_build/js-abi"
CODECS = (
    "crc32",
    "flate",
    "zlib",
    "gzip",
    "deflate",
    "stream_encode",
    "stream_decode",
)


def parse_sections(module: bytes) -> list[tuple[int, bytes]]:
    """Return [(section_id, payload_bytes), ...] for a core Wasm binary."""
    if module[:8] != b"\0asm\1\0\0\0":
        raise ValueError("expected a core Wasm module")
    pos = 8
    sections = []
    while pos < len(module):
        sid = module[pos]
        size, pos = read_u32(module, pos + 1)
        end = pos + size
        if end > len(module):
            raise ValueError("truncated Wasm section")
        sections.append((sid, module[pos:end]))
        pos = end
    return sections


def parse_exports(payload: bytes) -> list[tuple[str, int, int]]:
    """Return [(name, kind, index), ...] from a Wasm export section payload."""
    count, pos = read_u32(payload, 0)
    entries = []
    for _ in range(count):
        nlen, pos = read_u32(payload, pos)
        name = payload[pos : pos + nlen].decode("utf-8")
        pos += nlen
        kind = payload[pos]
        pos += 1
        idx, pos = read_u32(payload, pos)
        entries.append((name, kind, idx))
    if pos != len(payload):
        raise ValueError("trailing bytes in export section")
    return entries


def verify_memory_export_artifact(src: bytes, dst: bytes) -> list[dict]:
    """Verify that dst differs from src ONLY by adding (export "memory" (memory 0))."""
    src_secs = parse_sections(src)
    dst_secs = parse_sections(dst)
    src_non_exp = [(sid, body) for sid, body in src_secs if sid != 7]
    dst_non_exp = [(sid, body) for sid, body in dst_secs if sid != 7]
    if src_non_exp != dst_non_exp:
        raise ValueError("non-export Wasm sections differ between source and exported artifact")
    src_exp_secs = [body for sid, body in src_secs if sid == 7]
    dst_exp_secs = [body for sid, body in dst_secs if sid == 7]
    if len(dst_exp_secs) != 1:
        raise ValueError(f"expected exactly 1 export section in artifact, got {len(dst_exp_secs)}")
    src_exports = parse_exports(src_exp_secs[0]) if src_exp_secs else []
    dst_exports = parse_exports(dst_exp_secs[0])
    mem_export = ("memory", 2, 0)
    if mem_export not in dst_exports:
        raise ValueError("exported artifact is missing (export \"memory\" (memory 0))")
    expected = src_exports if mem_export in src_exports else src_exports + [mem_export]
    if dst_exports != expected:
        raise ValueError(f"unexpected export list: {dst_exports!r} != {expected!r}")
    kinds = {0: "function", 1: "table", 2: "memory", 3: "global", 4: "tag"}
    return [
        {"name": name, "kind": kinds.get(kind, str(kind)), "index": idx}
        for name, kind, idx in dst_exports
    ]


def validate_wasm(path: Path, require_tool: bool) -> bool:
    tool = shutil.which("wasm-tools")
    if tool is None:
        if require_tool:
            raise RuntimeError("wasm-tools not found on PATH")
        return False
    subprocess.run([tool, "validate", str(path)], check=True)
    return True


def export_all(
    build_dir: Path,
    out_dir: Path,
    codecs: tuple[str, ...] = CODECS,
    check: bool = False,
    require_wasm_tools: bool = False,
) -> dict:
    if not check:
        out_dir.mkdir(parents=True, exist_ok=True)
    entries = {}
    validated = False
    for name in codecs:
        src_path = build_dir / name / f"{name}.wasm"
        if not src_path.is_file():
            raise FileNotFoundError(f"missing verified release binary: {src_path}")
        src_bytes = src_path.read_bytes()
        exported_bytes = expose_memory(src_bytes)
        exports = verify_memory_export_artifact(src_bytes, exported_bytes)
        dst_path = out_dir / f"{name}.wasm"
        if check:
            if not dst_path.is_file():
                raise FileNotFoundError(f"missing exported artifact: {dst_path}")
            if dst_path.read_bytes() != exported_bytes:
                raise ValueError(f"exported artifact out of date: {dst_path}")
        else:
            dst_path.write_bytes(exported_bytes)
        validated = validate_wasm(dst_path, require_wasm_tools) or validated
        entries[name] = {
            "source_path": str(src_path.relative_to(ROOT))
            if src_path.is_relative_to(ROOT)
            else str(src_path),
            "artifact": f"{name}.wasm",
            "source_bytes": len(src_bytes),
            "exported_bytes": len(exported_bytes),
            "source_sha256": hashlib.sha256(src_bytes).hexdigest(),
            "exported_sha256": hashlib.sha256(exported_bytes).hexdigest(),
            "exports": exports,
            "non_export_sections_identical": True,
        }
    manifest = {
        "schema_version": 1,
        "wasm_tools_validated": validated,
        "codecs": entries,
    }
    manifest_path = out_dir / "manifest.json"
    manifest_text = json.dumps(manifest, indent=2) + "\n"
    if check:
        if not manifest_path.is_file():
            raise FileNotFoundError(f"missing manifest: {manifest_path}")
        if manifest_path.read_text() != manifest_text:
            raise ValueError(f"manifest out of date: {manifest_path}")
    else:
        manifest_path.write_text(manifest_text)
    return manifest


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--build-dir", type=Path, default=BUILD)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--require-wasm-tools", action="store_true")
    args = ap.parse_args()
    manifest = export_all(
        args.build_dir,
        args.out,
        check=args.check,
        require_wasm_tools=args.require_wasm_tools,
    )
    print(
        json.dumps(
            {
                "status": "OK",
                "mode": "check" if args.check else "export",
                "out": str(args.out),
                "codecs": len(manifest["codecs"]),
                "wasm_tools_validated": manifest["wasm_tools_validated"],
            }
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
