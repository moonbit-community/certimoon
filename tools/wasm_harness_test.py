"""Unit tests for tools/wasm_harness.py."""

import hashlib
from pathlib import Path
import tempfile
import unittest

import wasm_harness as wh


def make_section(sid: int, payload: bytes) -> bytes:
    return bytes([sid]) + wh.encode_uleb128(len(payload)) + payload


def make_export(name: bytes, kind: int = 0, index: int = 0) -> bytes:
    return wh.encode_uleb128(len(name)) + name + bytes([kind]) + wh.encode_uleb128(index)


MEMORY_SEC = make_section(5, b"\x01\x00\x01")  # 1 memory, min=1
TYPE_SEC = make_section(1, b"\x01\x60\x00\x00")  # () -> ()
FUNC_SEC = make_section(3, b"\x01\x00")
CODE_SEC = make_section(10, b"\x01\x02\x00\x0b")
MEM_EXPORT = make_export(b"memory", 2, 0)


class Leb128Test(unittest.TestCase):
    def test_roundtrip_edge_values(self):
        edges = [
            (0, b"\x00"),
            (1, b"\x01"),
            (127, b"\x7f"),
            (128, b"\x80\x01"),
            (255, b"\xff\x01"),
            (16383, b"\xff\x7f"),
            (16384, b"\x80\x80\x01"),
            (2**21 - 1, b"\xff\xff\x7f"),
            (2**21, b"\x80\x80\x80\x01"),
            (2**28 - 1, b"\xff\xff\xff\x7f"),
            (2**28, b"\x80\x80\x80\x80\x01"),
            (2**32 - 1, b"\xff\xff\xff\xff\x0f"),
        ]
        for value, expected_bytes in edges:
            with self.subTest(value=value):
                encoded = wh.encode_uleb128(value)
                self.assertEqual(encoded, expected_bytes)
                self.assertEqual(wh.decode_uleb128(encoded, 0), (value, len(encoded)))
                # Decode from non-zero offset with surrounding padding bytes.
                padded = b"\xaa\xbb" + encoded + b"\xcc"
                self.assertEqual(wh.decode_uleb128(padded, 2), (value, 2 + len(encoded)))

    def test_non_minimal_padded_encodings_accepted(self):
        self.assertEqual(wh.decode_uleb128(b"\x80\x00", 0), (0, 2))
        self.assertEqual(wh.decode_uleb128(b"\x83\x00", 0), (3, 2))
        self.assertEqual(wh.decode_uleb128(b"\x80\x80\x80\x80\x00", 0), (0, 5))
        self.assertEqual(wh.decode_uleb128(b"\xff\xff\xff\xff\x0f", 0), (2**32 - 1, 5))

    def test_decode_rejects_invalid_and_truncated(self):
        bad_inputs = [
            b"",
            b"\x80",
            b"\x80\x80\x80\x80",
            b"\x80\x80\x80\x80\x80\x00",  # > 5 bytes
            b"\xff\xff\xff\xff\x10",  # 2**32 overflow
            b"\x80\x80\x80\x80\x10",  # high bit set in 5th byte
        ]
        for raw in bad_inputs:
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                wh.decode_uleb128(raw, 0)
        with self.assertRaises(ValueError):
            wh.decode_uleb128(b"\x01", -1)
        with self.assertRaises(ValueError):
            wh.decode_uleb128(b"\x01", 1)

    def test_encode_rejects_out_of_range_and_bool(self):
        for bad in (-1, -100, 1 << 32, 1 << 40, True, False):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                wh.encode_uleb128(bad)


class SectionAndExposeMemoryTest(unittest.TestCase):
    def test_parse_sections_and_exports(self):
        exp_payload = wh.encode_uleb128(2) + make_export(b"fn", 0, 0) + MEM_EXPORT
        mod = wh.WASM_HEADER + TYPE_SEC + FUNC_SEC + MEMORY_SEC + make_section(7, exp_payload) + CODE_SEC
        sections = wh.parse_sections(mod)
        self.assertEqual([sid for sid, _ in sections], [1, 3, 5, 7, 10])
        self.assertEqual(
            wh.parse_exports(sections[3][1]),
            [("fn", 0, 0), ("memory", 2, 0)],
        )

    def test_parse_sections_rejects_invalid_header_and_truncation(self):
        for bad in (b"", b"\0asm\2\0\0\0", wh.WASM_HEADER + b"\x01\x05\x00"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                wh.parse_sections(bad)

    def test_parse_exports_rejects_truncated_and_trailing(self):
        for bad in (b"\x01", b"\x01\x03ab", b"\x01\x02ab", b"\x00\xff"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                wh.parse_exports(bad)

    def test_expose_memory_idempotent_and_multi_section_ordering(self):
        custom_before = make_section(0, b"\x04namehello")
        custom_after = make_section(0, b"\x03endxyz")
        global_sec = make_section(6, b"\x01\x7f\x00\x41\x00\x0b")
        start_sec = make_section(8, b"\x00")
        data_sec = make_section(11, b"\x01\x00\x41\x00\x0b\x03abc")

        # No export section initially: section 7 must be inserted after globals (6)
        # and before start (8) / code (10) / data (11).
        prefix = wh.WASM_HEADER + custom_before + TYPE_SEC + FUNC_SEC + MEMORY_SEC + global_sec
        suffix = start_sec + CODE_SEC + data_sec + custom_after
        mod = prefix + suffix

        patched = wh.expose_memory(mod)
        self.assertEqual(patched, prefix + make_section(7, b"\x01" + MEM_EXPORT) + suffix)
        # Idempotent on second call.
        self.assertEqual(wh.expose_memory(patched), patched)
        # Non-export sections are byte-for-byte identical.
        self.assertEqual(
            [(sid, body) for sid, body in wh.parse_sections(mod) if sid != 7],
            [(sid, body) for sid, body in wh.parse_sections(patched) if sid != 7],
        )

    def test_expose_memory_appends_to_existing_export_section(self):
        exp_payload = wh.encode_uleb128(1) + make_export(b"run", 0, 0)
        mod = wh.WASM_HEADER + TYPE_SEC + FUNC_SEC + MEMORY_SEC + make_section(7, exp_payload) + CODE_SEC
        patched = wh.expose_memory(mod)
        sections = wh.parse_sections(patched)
        self.assertEqual([sid for sid, _ in sections], [1, 3, 5, 7, 10])
        self.assertEqual(
            wh.parse_exports(sections[3][1]),
            [("run", 0, 0), ("memory", 2, 0)],
        )
        self.assertEqual(wh.expose_memory(patched), patched)

    def test_expose_memory_imported_memory_and_error_cases(self):
        # Imported memory with no defined memory section.
        imp_payload = b"\x01\x03env\x03mem\x02\x00\x01"
        mod = wh.WASM_HEADER + make_section(2, imp_payload)
        patched = wh.expose_memory(mod)
        self.assertEqual(patched, mod + make_section(7, b"\x01" + MEM_EXPORT))

        # No defined or imported memory -> error.
        with self.assertRaisesRegex(ValueError, "no linear memory"):
            wh.expose_memory(wh.WASM_HEADER + TYPE_SEC)

        # Conflicting export named "memory" (function instead of memory 0).
        conflict = wh.WASM_HEADER + MEMORY_SEC + make_section(7, b"\x01" + make_export(b"memory", 0, 0))
        with self.assertRaisesRegex(ValueError, "already in use"):
            wh.expose_memory(conflict)

        # Duplicate export section.
        dup = wh.WASM_HEADER + MEMORY_SEC + make_section(7, b"\x00") * 2
        with self.assertRaisesRegex(ValueError, "duplicate export section"):
            wh.expose_memory(dup)


class HashingAndHelpersTest(unittest.TestCase):
    def test_sha256_file_and_bytes(self):
        # Test both empty file and >64 KiB file spanning multiple read chunks.
        with tempfile.TemporaryDirectory() as tmp:
            empty_path = Path(tmp) / "empty.bin"
            empty_path.write_bytes(b"")
            self.assertEqual(wh.sha256_file(empty_path), hashlib.sha256(b"").hexdigest())
            self.assertEqual(wh.sha256_bytes(b""), wh.sha256_file(empty_path))

            large = bytes(range(256)) * 600  # 153,600 bytes (> 2 chunks)
            large_path = Path(tmp) / "large.bin"
            large_path.write_bytes(large)
            expected = hashlib.sha256(large).hexdigest()
            self.assertEqual(wh.sha256_file(large_path), expected)
            self.assertEqual(wh.sha256_bytes(large), expected)

    def test_paths_and_node_json_helper(self):
        self.assertEqual(wh.wasm_path("crc32"), wh.BUILD_BINVERIFY / "crc32/crc32.wasm")
        result = wh.run_node_json(
            "const x = JSON.parse(require('fs').readFileSync(0, 'utf8'));"
            "console.log(JSON.stringify({sum: x.a + x.b}));",
            {"a": 19, "b": 23},
        )
        self.assertEqual(result, {"sum": 42})


if __name__ == "__main__":
    unittest.main()
