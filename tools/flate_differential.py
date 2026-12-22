"""Compare raw DEFLATE with Python zlib and check the complete Wasm memory."""
import argparse
from base64 import b64decode
from itertools import permutations
import json
from pathlib import Path
import random
import subprocess
import zlib

import zlib_differential as corpus


# RFC 1951 allows up to 32 transmitted lengths. Python zlib rejects
# even an unused all-zero tail beyond 30. Check these two EOB streams
# against their explicit RFC expectation, separately from the oracle.
EXTRA_DISTANCES = {
    corpus.packed(corpus.dynamic(257, nd, [(18, 138), (18, 118), 1, (18, nd)], "0"))
    for nd in (31, 32)
}


WASM = Path("_build/wasm/release/build/moonbit-community/certimoon/binverify/flate/flate.wasm")


def raw_streams():
    """Reuse the RFC edge cases without using the zlib ABI as the oracle."""
    seen = EXTRA_DISTANCES.copy()
    for encoded, _, status, _, metadata, *_ in corpus.cases():
        if status < 0 or not metadata:
            continue
        stream = b64decode(encoded)[2:metadata[0] - 4]
        if stream not in seen:
            seen.add(stream)
            yield stream

    rng = random.Random(1951)
    for strategy in (zlib.Z_DEFAULT_STRATEGY, zlib.Z_FIXED, zlib.Z_HUFFMAN_ONLY, zlib.Z_RLE):
        for n in (0, 1, 2, 31, 255, 257, 4095, 32768, 65537):
            block = rng.randbytes(97)
            data = (block * (n // len(block) + 1))[:n]
            encoder = zlib.compressobj(6, wbits=-15, strategy=strategy)
            yield encoder.compress(data) + encoder.flush()


def valid(stream):
    source = stream + b"\x03\x00trailing\xff\xff"
    decoder = zlib.decompressobj(wbits=-15)
    output = decoder.decompress(source)
    assert decoder.eof
    used = len(source) - len(decoder.unused_data)
    assert used == len(stream)
    writes = list(corpus.commands(stream, raw=True))
    n = len(output)
    assert (writes[-1][1] if writes else 0) == n
    encode = corpus.b64
    yield encode(stream), n, n, encode(output), [used]
    yield encode(source), n, n, encode(output), [used], 4103
    yield encode(source), n + 13, n, encode(output), [used]
    # The status changes on the byte completing the first command too
    # large for the destination. Only earlier commands can have committed.
    for cap in sorted({0, n // 2, n - 1}):
        if not 0 <= cap < n:
            continue
        need = next(end for end, size in writes if size > cap)
        for end in sorted({need - 1, need, used}):
            prefix = max((size for pos, size in writes if pos <= end and size <= cap),
                         default=0)
            yield encode(stream[:end]), cap, -2 if end >= need else -1, encode(output[:prefix]), None

    # Exercise every cut of small streams. Bound the request size for
    # large incompressible and highly expanding payloads.
    cuts = range(used) if used <= 280 and n <= 4096 else sorted({0, 1, used // 2, used - 1})
    for end in cuts:
        partial = zlib.decompressobj(wbits=-15)
        decoded = partial.decompress(stream[:end])
        assert not partial.eof and output.startswith(decoded)
        prefix = max((size for pos, size in writes if pos <= end), default=0)
        assert prefix <= len(decoded)
        yield encode(stream[:end]), n, -1, encode(output[:prefix]), None


def cases():
    for stream in raw_streams():
        yield from valid(stream)
    for stream in sorted(EXTRA_DISTANCES):
        yield corpus.b64(stream), 0, 0, "", [len(stream)]
    for bad in ("07", "010000ff00", "030200", "1b0300", "033e00", "037e00",
                "000100feff4107"):
        stream = bytes.fromhex(bad)
        decoder = zlib.decompressobj(wbits=-15)
        try:
            decoder.decompress(stream)
        except zlib.error:
            prefix = b"A" if stream.endswith(b"A\x07") else b""
            yield corpus.b64(stream), 7, -1, corpus.b64(prefix), None
        else:
            raise AssertionError(f"Python accepted malformed stream {bad}")
    for nw in (0, 1, 7, 8, 4095):
        for stream in (b"", b"\x07", b"\x73\x04\x02\x00"):
            yield corpus.b64(stream), 4, -4, "", None, nw
    yield "", 0, -4, "", None, 0, True
    yield "", 0, -1, "", None, 4096, True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, default=WASM)
    args = parser.parse_args()
    corpus.run_dict(args.wasm, False)
    vectors = list(cases())
    orders = list(permutations(range(3)))
    request = {"entry": "flate_inflate", "binary": corpus.b64(corpus.expose_memory(args.wasm.read_bytes())),
               "cases": vectors, "orders": orders}
    subprocess.run(["node", "-e", corpus.RUNNER], input=json.dumps(request), text=True, check=True)
    print(f"ok: {len(vectors) * len(orders)} raw Wasm executions passed Python zlib and "
          f"whole-memory ABI checks across {len(orders)} placements")


if __name__ == "__main__":
    main()
