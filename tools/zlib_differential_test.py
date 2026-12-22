"""The memory adapter edits section 7 on a test copy only."""

import unittest

from zlib_differential import expose_memory, read_u32, u32

WASM = b"\0asm\1\0\0\0"
MEMORY = b"\5\3\1\0\1"
EXPORT = b"\6memory\2\0"


def section(kind, payload):
    return bytes([kind]) + u32(len(payload)) + payload


def export(name, kind=2, index=0):
    return u32(len(name)) + name + bytes([kind]) + u32(index)


class ExposeMemoryTest(unittest.TestCase):
    def test_insert_without_exports_preserves_custom_data_and_code(self):
        old_patch = b"\x07\x10\x01\x0czlib_inflate\x00\x03"
        custom = section(0, b"\x03tag" + old_patch * 12)
        before = WASM + custom + section(1, b"\1\x60\0\0") + section(3, b"\1\0") + MEMORY
        after = section(8, b"\0") + section(10, b"\1\2\0\x0b")
        after += section(11, b"\1\0\x41\0\x0b" + u32(len(old_patch)) + old_patch) + custom
        self.assertEqual(expose_memory(before + after), before + section(7, b"\1" + EXPORT) + after)
        self.assertEqual(expose_memory(WASM + MEMORY), WASM + MEMORY + section(7, b"\1" + EXPORT))

    def test_preserve_alias_large_counts_names_and_lengths(self):
        before = WASM + MEMORY
        for aliases in [[], [b"a" * 115], [b"ram", b"x" * 170],
                        [str(i).encode() for i in range(127)]]:
            with self.subTest(count=len(aliases)):
                entries = b"".join(export(n) for n in aliases)
                old = before + section(7, u32(len(aliases)) + entries)
                want = before + section(7, u32(len(aliases) + 1) + entries + EXPORT)
                self.assertEqual(expose_memory(old), want)
                self.assertEqual(expose_memory(want), want)

    def test_existing_export_and_padded_leb_are_unchanged(self):
        entries = export(b"other", 0, 300) + EXPORT + export("表".encode(), 1, 0)
        module = WASM + MEMORY + section(7, b"\x83\0" + entries)
        self.assertEqual(expose_memory(module), module)
        inputs = b"\1\1m\1x\2\0\1"
        imported = WASM + section(2, inputs)
        self.assertEqual(expose_memory(imported), imported + section(7, b"\1" + EXPORT))

    def test_imports_without_defined_memory(self):
        def imported(*descriptors):
            payload = u32(len(descriptors)) + b"".join(b"\1m\1x" + d for d in descriptors)
            return WASM + section(2, payload)

        others = [b"\0" + u32(300), b"\1\x70\1\1\4", b"\3\x7f\0", b"\4\0\1"]
        module = imported(*others, b"\2\0\1")
        self.assertEqual(expose_memory(module), module + section(7, b"\1" + EXPORT))
        for no_memory in (imported(*others), WASM + section(5, b"\0")):
            with self.assertRaisesRegex(ValueError, "no linear memory"):
                expose_memory(no_memory)

    def test_bad_sections_and_name_conflicts_are_rejected(self):
        for bad in [b"", WASM, WASM + MEMORY + b"\7\x80", WASM + MEMORY + b"\7\4\1",
                    WASM + MEMORY + b"\7\1\1", WASM + MEMORY + section(7, b"\0junk"),
                    WASM + MEMORY + section(7, b"\1" + export(b"memory", 0)),
                    WASM + MEMORY + section(7, b"\1" + export(b"memory", 2, 1)),
                    WASM + MEMORY + section(7, b"\0") * 2]:
            with self.subTest(module=bad), self.assertRaises(ValueError):
                expose_memory(bad)

    def test_leb_boundaries(self):
        for n in (0, 127, 128, 16383, 16384, 2**32 - 1):
            data = u32(n)
            self.assertEqual(read_u32(data, 0), (n, len(data)))
        for bad in (b"\x80", b"\xff" * 4 + b"\x10", b"\x80" * 5 + b"\0"):
            with self.assertRaises(ValueError):
                read_u32(bad, 0)


if __name__ == "__main__":
    unittest.main()
