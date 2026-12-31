"""Independent heap-based DEFLATE tree model and private helper test vectors."""
from collections import Counter
from heapq import heapify, heappop, heappush
from itertools import groupby
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import zlib

from wasm_harness import ROOT, b64, load_wasm_b64

ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]


def tree(weights, depth, image=None):
    """Heap tie order: leaves (symbol order), then nodes (creation order)."""
    freq = list(weights)
    if depth == 7 and sum(bool(f) for f in freq) == 1:
        freq[int(bool(freq[0]))] = 1
    for attempt in range(17):
        leaves = sorted((f, s) for s, f in enumerate(freq) if f)
        nodes = [(f, s) for f, s in leaves]
        heap = [(f, i) for i, (f, _) in enumerate(leaves)]
        heapify(heap)
        children = []
        while len(heap) > 1:
            a, i = heappop(heap)
            b, j = heappop(heap)
            heappush(heap, (a + b, len(nodes)))
            nodes.append((a + b, 511))
            children.append((i, j))
        levels = [0] * len(nodes)
        levels[-1] = int(len(nodes) == 1)
        for i in reversed(range(len(children))):
            left, right = children[i]
            levels[left] = levels[right] = levels[i + len(leaves)] + 1
        if max(levels) <= depth:
            lengths = [0] * len(freq)
            for (_, s), length in zip(leaves, levels):
                lengths[s] = length
            if image:
                image(8192, [f << 9 | s for f, s in nodes])
                image(10496, levels)
            return lengths, freq, attempt
        freq = [(f + 1) // 2 for f in freq]
    raise AssertionError("rescaling exhausted")


def rle(widths):
    for w, group in groupby(widths):
        n = len(list(group))
        if w:
            yield w, 0, 0
            n -= 1
        while n >= 3:
            if w:
                k = min(n, 6)
                yield 16, k - 3, 2
            elif n >= 11:
                k = min(n, 138)
                yield 18, k - 11, 7
            else:
                k = min(n, 10)
                yield 17, k - 3, 3
            n -= k
        yield from [(w, 0, 0)] * n


def canonical(lens, depth, image):
    """Assign by sorted (length, symbol), counting slots at full depth."""
    codes = [(0, 0)] * len(lens)
    occupied = 0
    for width, s in sorted((w, s) for s, w in enumerate(lens) if w):
        code = occupied >> (depth - width)
        codes[s] = int(f"{code:0{width}b}"[::-1], 2), width
        occupied += 1 << (depth - width)
    assert occupied == 1 << depth or (depth == 15 and sum(lens) == 1)
    hist = Counter(lens)
    hist[0] = 0
    image(6144, [hist[d] for d in range(16)])
    image(6212, [sum(hist[i] << (d - i) for i in range(1, d+1)) for d in range(1, depth+1)])
    return codes


def dynamic(tokens, fixed):
    """Return header/payload fields and every scratch byte modified by this block."""
    changes = {}

    def image(off, words):
        for j, x in enumerate(words):
            changes[off + 4*j] = x

    image(0, [fixed])
    image(16, struct.unpack('<5I', bytes(ORDER + [0])))
    image(64, [0] * 340)
    lf = Counter([256] + [v & 511 for v in tokens])
    df = Counter((v >> 14) & 31 for v in tokens if (v & 511) > 256) or {0: 1}
    nl, nd = max(lf) + 1, max(df) + 1
    assert 257 <= nl <= 286 and 1 <= nd <= 30

    def build(hist, size, off, pos, depth):
        lengths, rescaled, _ = tree([hist.get(i, 0) for i in range(size)], depth, image)
        image(off, rescaled)
        image(pos, lengths)
        return lengths

    ll = build(lf, 286, 64, 1536, 15)[:nl]
    dd = build(df, 30, 1216, 2688, 15)[:nd]
    image(6656, ll + dd)
    runs = list(rle(ll + dd))
    image(3072, [s | x << 8 for s, x, _ in runs])
    cl = build(Counter(s for s, _, _ in runs), 19, 1344, 2816, 7)
    nc = max(4, max(i+1 for i, s in enumerate(ORDER) if cl[s]))
    cc, lc, dc = [canonical(lens, d, image) for lens, d in [(cl, 7), (ll, 15), (dd, 15)]]
    for off, codes in [(1536, lc), (2688, dc), (2816, cc)]:
        image(off, [c << 8 | w for c, w in codes])
    fields = [(nl - 257, 5), (nd - 1, 5), (nc - 4, 4)]
    fields.extend((cl[i], 3) for i in ORDER[:nc])
    header = [(nl - 257 | (nd - 1) << 5 | (nc - 4) << 10) << 8 | 14]
    header.extend(v << 8 | w for v, w in fields[3:])
    for s, x, k in runs:
        c, w = cc[s]
        fields.extend([(c, w), (x, k)])
        header.append((c | x << w) << 8 | (w + k))
    image(4608, header)
    for v in tokens:
        s = v & 511
        fields.append(lc[s])
        if s > 256:
            ds = (v >> 14) & 31
            fields.extend([((v >> 9) & 31, 0 if s == 285 else max(0, (s-257)//4-1)),
                           dc[ds], (v >> 19, max(0, ds//2-1))])
    fields.append(lc[256])
    # Coalesce consecutive writes. Gaps keep the previous block's bytes.
    regions = []
    for _, group in groupby(enumerate(sorted(changes)), lambda pair: pair[1] - 4*pair[0]):
        offsets = [off for _, off in group]
        raw = struct.pack(f'<{len(offsets)}I', *(changes[off] for off in offsets))
        regions.append([offsets[0], b64(zlib.compress(raw, 1))])
    return fields, regions


def build_probe_module():
    """Compile named probes alongside the real private MoonBit and WAT helpers."""
    source = ROOT / "zlib.wasm"
    with tempfile.TemporaryDirectory(prefix="deflate-probes-") as tmp:
        root = Path(tmp)
        shutil.copy(source / "moon.mod", root)
        shutil.copytree(source / "raw", root / "raw")
        package = root / "raw/deflate"
        shutil.copy(Path(__file__).with_name("deflate_probes.mbt"), package)
        manifest = package / "moon.pkg"
        manifest.write_text('pkgtype(kind: "foreign_library")\n' + manifest.read_text())
        subprocess.run(["moon", "build", "raw/deflate", "--target", "wasm", "--release"],
                       cwd=root, check=True, stdout=subprocess.DEVNULL)
        return load_wasm_b64(root / "_build/wasm/release/build/raw/deflate/deflate.wasm")


def adversarial():
    # The token matcher cannot realize arbitrary histograms. Drive the private
    # tree helpers as well, checking both the lengths and rescaling.
    builds = []
    for size, depth, used in [(286, 15, 20), (30, 15, 17), (19, 7, 10), (19, 7, 1)]:
        fib = [1, 1]
        while len(fib) < used:
            fib.append(sum(fib[-2:]))
        f = fib[:used] + [0] * (size - used)
        lengths, rescaled, rounds = tree(f, depth)
        if used > 1:
            assert rounds > 0 and sum(f) <= 32768
        else:
            assert lengths.count(1) == 2
        builds.append((f, depth, lengths, rescaled))
    runs = []
    for n in [2, 3, 4, 5, 6, 7, 10, 11, 137, 138, 139, 276]:
        for value in (0, 5):
            # Include a run that crosses the LL/DS split.
            lens = [1] * (258 - n) + [value] * n + [2] * 20 if n <= 258 else [value] * n
            runs.append((lens[:257], lens[257:], [s | x << 8 for s, x, _ in rle(lens)]))
    return dict(builds=builds, runs=runs)
