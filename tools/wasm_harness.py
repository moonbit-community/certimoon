"""Shared Wasm binary, hashing, path, and Node.js runner helpers for tools/.

Centralizes low-level Wasm binary inspection/patching (unsigned LEB128,
section/export parsing, and linear memory export patching), repository build
paths, SHA-256 helpers, and JSON-over-stdin Node.js subprocess execution.
"""

from __future__ import annotations

from base64 import b64encode
from collections.abc import Iterable, Iterator
import hashlib
import json
from pathlib import Path
import subprocess
from typing import Any

ROOT: Path = Path(__file__).resolve().parents[1]
BUILD_BINVERIFY: Path = (
    ROOT / "_build/wasm/release/build/moonbit-community/certimoon/binverify"
)
DEFAULT_JS_ABI_OUT: Path = ROOT / "_build/js-abi"
CODECS: tuple[str, ...] = (
    "crc32",
    "flate",
    "zlib",
    "gzip",
    "deflate",
    "stream_encode",
    "stream_decode",
)
WASM_HEADER: bytes = b"\0asm\1\0\0\0"


def wasm_path(codec: str, build_dir: Path = BUILD_BINVERIFY) -> Path:
    """Return the verified release .wasm path for a codec under build_dir."""
    return build_dir / codec / f"{codec}.wasm"


def decode_uleb128(data: bytes | bytearray | memoryview, pos: int = 0) -> tuple[int, int]:
    """Decode a Wasm unsigned 32-bit LEB128 integer (varuint32).

    Accepts valid non-minimal (zero-padded) encodings up to 5 bytes, matching
    the core Wasm binary specification.
    """
    if pos < 0:
        raise ValueError("negative LEB128 offset")
    n = 0
    for shift in range(0, 35, 7):
        if pos >= len(data):
            raise ValueError("truncated LEB128")
        b = data[pos]
        pos += 1
        n |= (b & 127) << shift
        if b < 128 and n < 1 << 32:
            return n, pos
    raise ValueError("invalid varuint32")


def encode_uleb128(value: int) -> bytes:
    """Encode an unsigned 32-bit integer as minimal LEB128 (varuint32)."""
    if isinstance(value, bool) or not 0 <= value < 1 << 32:
        raise ValueError("varuint32 out of range")
    data = bytearray()
    while value >= 128:
        data.append(128 | (value & 127))
        value >>= 7
    data.append(value)
    return bytes(data)


# Legacy aliases retained for callers expecting the original short names.
read_u32 = decode_uleb128
u32 = encode_uleb128


def iter_sections(module: bytes) -> Iterator[tuple[int, int, int, bytes]]:
    """Yield (section_id, start, end, payload) for every section in a core Wasm module."""
    if module[:8] != WASM_HEADER:
        raise ValueError("expected a core Wasm module")
    pos = 8
    while pos < len(module):
        start = pos
        sid = module[pos]
        size, pos = decode_uleb128(module, pos + 1)
        end = pos + size
        if end > len(module):
            raise ValueError("truncated Wasm section")
        yield sid, start, end, module[pos:end]
        pos = end


def parse_sections(module: bytes) -> list[tuple[int, bytes]]:
    """Return [(section_id, payload_bytes), ...] for a core Wasm binary."""
    return [(sid, payload) for sid, _, _, payload in iter_sections(module)]


def parse_exports(payload: bytes) -> list[tuple[str, int, int]]:
    """Return [(name, kind, index), ...] from a Wasm export section payload."""
    count, pos = decode_uleb128(payload, 0)
    entries: list[tuple[str, int, int]] = []
    for _ in range(count):
        nlen, pos = decode_uleb128(payload, pos)
        if pos + nlen >= len(payload):
            raise ValueError("truncated export name or kind")
        name = payload[pos : pos + nlen].decode("utf-8")
        pos += nlen
        kind = payload[pos]
        idx, pos = decode_uleb128(payload, pos + 1)
        entries.append((name, kind, idx))
    if pos != len(payload):
        raise ValueError("trailing bytes in export section")
    return entries


def imports_memory(payload: bytes) -> bool:
    """Walk Wasm import section descriptors up to the first memory import, if any."""
    count, pos = decode_uleb128(payload, 0)

    def byte() -> int:
        nonlocal pos
        if pos >= len(payload):
            raise ValueError("truncated import descriptor")
        pos += 1
        return payload[pos - 1]

    def skip_leb() -> None:
        # Type references can be signed, and table64 has 64-bit limits.
        while byte() & 128:
            pass

    for _ in range(count):
        for _ in range(2):  # module and field names
            length, pos = decode_uleb128(payload, pos)
            if pos + length > len(payload):
                raise ValueError("truncated import name")
            pos += length
        kind = byte()
        if kind == 2:
            return True
        if kind == 0:  # function type
            skip_leb()
        elif kind in (1, 3):  # table or global
            if byte() in (0x63, 0x64):  # (ref null ht) or (ref ht)
                skip_leb()
            flags = byte()
            if kind == 1:
                skip_leb()
                if flags & 1:
                    skip_leb()
        elif kind == 4:  # tag
            byte()
            skip_leb()
        else:
            raise ValueError("unknown import kind")
    return False


def expose_memory(module: bytes) -> bytes:
    """Return a core Wasm module with linear memory 0 exported as "memory".

    Preserves every non-export section byte-for-byte. If (export "memory"
    (memory 0)) is already present, returns the original bytes unchanged.
    """
    insert = len(module)
    exports: tuple[int, int, bytes] | None = None
    imports: bytes | None = None
    has_memory = False
    for section, start, end, payload in iter_sections(module):
        if section == 2:
            imports = payload
        elif section == 5:
            has_memory = decode_uleb128(payload, 0)[0] > 0
        elif section == 7:
            if exports is not None:
                raise ValueError("duplicate export section")
            exports = (start, end, payload)
        # Start, element, data count, code, data. Tags precede globals.
        if section in (8, 9, 12, 10, 11):
            insert = min(insert, start)

    if exports is None:
        start = end = insert
        payload = b"\0"
    else:
        start, end, payload = exports

    count, first = decode_uleb128(payload, 0)
    pos = first
    present = False
    for _ in range(count):
        length, pos = decode_uleb128(payload, pos)
        if pos + length >= len(payload):
            raise ValueError("truncated export name or kind")
        name = payload[pos : pos + length]
        pos += length
        kind = payload[pos]
        index, pos = decode_uleb128(payload, pos + 1)
        if name == b"memory":
            if (kind, index) != (2, 0):
                raise ValueError("export name 'memory' already in use")
            present = True
    if pos != len(payload):
        raise ValueError("trailing bytes in export section")
    if present:
        return module
    if not has_memory and not (imports is not None and imports_memory(imports)):
        raise ValueError("no linear memory to export")
    new_payload = encode_uleb128(count + 1) + payload[first:] + b"\x06memory\x02\x00"
    return module[:start] + b"\x07" + encode_uleb128(len(new_payload)) + new_payload + module[end:]


def b64(data: bytes) -> str:
    """Encode bytes as ASCII base64."""
    return b64encode(data).decode("ascii")


def sha256_bytes(data: bytes) -> str:
    """Return the lowercase hex SHA-256 digest of bytes."""
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path | str) -> str:
    """Return the lowercase hex SHA-256 digest of a file."""
    digest = hashlib.sha256()
    with Path(path).open("rb") as fh:
        while chunk := fh.read(65536):
            digest.update(chunk)
    return digest.hexdigest()


def load_wasm_b64(path: Path | str, *, expose: bool = True) -> str:
    """Read a .wasm file, optionally expose memory 0, and return base64 ASCII."""
    raw = Path(path).read_bytes()
    return b64(expose_memory(raw) if expose else raw)


def load_codec_modules(
    codecs: Iterable[str],
    build_dir: Path = BUILD_BINVERIFY,
    *,
    expose: bool = True,
) -> dict[str, str]:
    """Load multiple verified codec .wasm modules as a {name: base64} map."""
    return {
        name: load_wasm_b64(wasm_path(name, build_dir), expose=expose)
        for name in codecs
    }


def _node_cmd(script: str, *, esm: bool = False) -> list[str]:
    cmd = ["node"]
    if esm:
        cmd.append("--input-type=module")
    cmd.extend(["-e", script])
    return cmd


def run_node(
    script: str,
    payload: Any,
    *,
    esm: bool = False,
    cwd: Path | str | None = None,
) -> None:
    """Execute a Node.js script with JSON payload on stdin, streaming stdout."""
    subprocess.run(
        _node_cmd(script, esm=esm),
        cwd=str(cwd) if cwd is not None else None,
        input=json.dumps(payload),
        text=True,
        check=True,
    )


def run_node_json(
    script: str,
    payload: Any,
    *,
    esm: bool = False,
    cwd: Path | str | None = None,
) -> Any:
    """Execute a Node.js script with JSON payload on stdin and parse JSON stdout."""
    output = subprocess.check_output(
        _node_cmd(script, esm=esm),
        cwd=str(cwd) if cwd is not None else None,
        input=json.dumps(payload),
        text=True,
    )
    return json.loads(output)
