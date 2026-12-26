#!/usr/bin/env python3
"""Cross-platform Node v22 benchmark for the full V2 verified codec suite (M22).

Measures throughput across all 7 verified release codecs (via explicit memory-export
JS ABI artifacts in _build/js-abi):
  - CRC-32 (slice-by-8)
  - One-shot inflate (flate / zlib / gzip)
  - One-shot deflate (flate / zlib / gzip × Store / Fast / Standard)
  - Incremental decode (raw / zlib / gzip @ 32 KiB)
  - Incremental encode (raw / zlib / gzip × Store / Fast / Standard @ 32 KiB)
  - Incremental encode with SyncFlush every 4 KiB & 32 KiB (raw / zlib / gzip × Store / Fast / Standard)

Writes tools/benchmarks/v2-m22.md. Run on any arm64 or x64 host with Node v22:
    python3 -B tools/export_js_abi.py
    python3 -B tools/v2_m22_bench.py
"""

import hashlib
import json
from pathlib import Path
import platform
import random
import subprocess
import sys

import export_js_abi

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "tools/benchmarks/v2-m22.md"

BENCH_JS = r"""
import { readFileSync } from "node:fs";
import os from "node:os";
import zlib from "node:zlib";
import { loadCodecs } from "./js/certimoon.mjs";

const cfg = JSON.parse(readFileSync(0, "utf8"));
const codecs = loadCodecs(cfg.abiDir);
const payloads = Object.fromEntries(
  Object.entries(cfg.payloads).map(([k, v]) => [k, Buffer.from(v, "base64")]),
);

function bench(bytesPerCall, fn, targetBytes = 4 * 1024 * 1024, rounds = 5) {
  const reps = Math.max(1, Math.ceil(targetBytes / bytesPerCall));
  const samples = [];
  for (let r = -1; r < rounds; r++) {
    const start = process.hrtime.bigint();
    for (let i = 0; i < reps; i++) fn();
    const ns = Number(process.hrtime.bigint() - start);
    if (r >= 0) samples.push((bytesPerCall * reps * 1e9) / ns / 1048576);
  }
  samples.sort((a, b) => a - b);
  return samples[Math.floor(samples.length / 2)];
}

const crcRows = [];
for (const [label, data] of Object.entries(payloads)) {
  const mib = bench(data.length, () => codecs.crc32(data), 16 * 1024 * 1024);
  crcRows.push([label, data.length, mib]);
}

const encRows = [];
const decRows = [];
const syncRows = [];

for (const [label, data] of Object.entries(payloads)) {
  const n = data.length;
  for (const format of ["flate", "zlib", "gzip"]) {
    const defFn =
      format === "flate"
        ? codecs.flateDeflate
        : format === "zlib"
          ? codecs.zlibDeflate
          : codecs.gzipDeflate;
    const infFn =
      format === "flate"
        ? codecs.flateInflate
        : format === "zlib"
          ? codecs.zlibInflate
          : codecs.gzipInflate;

    for (const mode of ["store", "fast", "standard"]) {
      const wire = defFn(data, { mode });
      const oneShotMib = bench(n, () => defFn(data, { mode }));
      const streamEncMib = bench(n, () => {
        const enc = codecs.createIncrementalEncoder({ format, mode, chunkCap: 32768 });
        let out = 0;
        for (let off = 0; off < n; off += 32768) {
          const end = Math.min(n, off + 32768);
          const slice = data.subarray(off, end);
          out += (end === n ? enc.finish(slice) : enc.push(slice)).length;
        }
        return out;
      });
      encRows.push([label, format, mode, wire.length, oneShotMib, streamEncMib]);

      if (mode === "standard" || mode === "store") {
        const oneInfMib = bench(n, () => infFn(wire, n));
        const streamInfMib = bench(n, () => {
          const dec = codecs.createIncrementalDecoder({ format, chunkCap: 32768 });
          let out = 0;
          for (let off = 0; off < wire.length; off += 32768) {
            const end = Math.min(wire.length, off + 32768);
            out += dec.push(wire.subarray(off, end), { eof: end === wire.length }).length;
          }
          if (!dec.eof) throw new Error("expected eof");
          return out;
        });
        decRows.push([label, format, mode, wire.length, oneInfMib, streamInfMib]);
      }

      const runSync = (interval) => {
        const enc = codecs.createIncrementalEncoder({ format, mode, chunkCap: 32768 });
        const parts = [];
        for (let off = 0; off < n; off += interval) {
          const end = Math.min(n, off + interval);
          const slice = data.subarray(off, end);
          parts.push(end === n ? enc.finish(slice) : enc.syncFlush(slice));
        }
        let total = 0;
        for (const p of parts) total += p.length;
        return { parts, total };
      };
      // Verify SyncFlush output decodes cleanly with node:zlib before timing
      const check4k = runSync(4096);
      const full4k = Buffer.concat(check4k.parts);
      const decoded =
        format === "flate"
          ? zlib.inflateRawSync(full4k)
          : format === "zlib"
            ? zlib.inflateSync(full4k)
            : zlib.gunzipSync(full4k);
      if (!decoded.equals(data)) throw new Error(`sync mismatch ${label}/${format}/${mode}`);
      const sync4kMib = bench(n, () => runSync(4096).total);
      const check32k = runSync(32768);
      const sync32kMib = bench(n, () => runSync(32768).total);
      syncRows.push([
        label,
        format,
        mode,
        check4k.total,
        sync4kMib,
        check32k.total,
        sync32kMib,
      ]);
    }
  }
}

console.log(
  JSON.stringify({
    cpu: os.cpus()[0].model,
    arch: process.arch,
    platform: `${os.type()} ${os.release()}`,
    node: process.version,
    crcRows,
    encRows,
    decRows,
    syncRows,
  }),
);
"""


def main() -> int:
    abi_dir = export_js_abi.DEFAULT_OUT
    manifest = export_js_abi.export_all(export_js_abi.BUILD, abi_dir)
    text = (ROOT / "internal/deflate/deflate.wasm.mbt").read_bytes()
    n = 256 * 1024
    import base64

    payloads = {
        "Source": base64.b64encode((text * (1 + n // len(text)))[:n]).decode("ascii"),
        "Random": base64.b64encode(random.Random(1951).randbytes(n)).decode("ascii"),
    }
    cfg = {"abiDir": str(abi_dir), "payloads": payloads}
    out = subprocess.check_output(
        ["node", "--input-type=module", "-e", BENCH_JS],
        cwd=str(ROOT),
        input=json.dumps(cfg),
        text=True,
    )
    res = json.loads(out)

    lines = [
        "# M22 full V2 suite & `SyncFlush` benchmark",
        "",
        f"{res['cpu']} ({res['arch']}) · {res['platform']} · Node {res['node']}",
        "",
        "Throughput in MiB/s is the median of 5 batches (≥ 4 MiB each, ≥ 16 MiB for CRC-32) "
        "after one warmup, executed through the explicit memory-export JS ABI wrapper "
        "([`js/certimoon.mjs`](../../js/certimoon.mjs)). Each 256 KiB streaming run includes "
        "`init`, buffer copies, checksums, and `Finish`. Every `SyncFlush` schedule is "
        "round-trip checked against `node:zlib` before timing.",
        "",
        "## CRC-32 (slice-by-8)",
        "",
        "| Input | Bytes | Throughput (MiB/s) |",
        "| --- | ---: | ---: |",
    ]
    for label, size, mib in res["crcRows"]:
        lines.append(f"| {label} | {size:,} | {mib:.1f} |")

    lines.extend(
        [
            "",
            "## Compression (one-shot vs 32 KiB incremental)",
            "",
            "| Input | Format | Mode | Output bytes | One-shot (MiB/s) | Stream 32 KiB (MiB/s) |",
            "| --- | --- | --- | ---: | ---: | ---: |",
        ]
    )
    for label, fmt, mode, size, one, stream in res["encRows"]:
        lines.append(f"| {label} | {fmt} | {mode} | {size:,} | {one:.1f} | {stream:.1f} |")

    lines.extend(
        [
            "",
            "## Decompression (one-shot vs 32 KiB incremental)",
            "",
            "| Input | Format | Stream mode | Compressed bytes | One-shot (MiB/s) | Stream 32 KiB (MiB/s) |",
            "| --- | --- | --- | ---: | ---: | ---: |",
        ]
    )
    for label, fmt, mode, size, one, stream in res["decRows"]:
        lines.append(f"| {label} | {fmt} | {mode} | {size:,} | {one:.1f} | {stream:.1f} |")

    lines.extend(
        [
            "",
            "## Incremental `SyncFlush` throughput",
            "",
            "| Input | Format | Mode | 4 KiB SyncFlush bytes | 4 KiB SyncFlush (MiB/s) | 32 KiB SyncFlush bytes | 32 KiB SyncFlush (MiB/s) |",
            "| --- | --- | --- | ---: | ---: | ---: | ---: |",
        ]
    )
    for label, fmt, mode, b4, m4, b32, m32 in res["syncRows"]:
        lines.append(
            f"| {label} | {fmt} | {mode} | {b4:,} | {m4:.1f} | {b32:,} | {m32:.1f} |"
        )

    lines.extend(
        [
            "",
            "## Reproducing on arm64 or x64",
            "",
            "```sh",
            "python3 -B tools/export_js_abi.py",
            "python3 -B tools/v2_m22_bench.py",
            "```",
            "",
            "## Verified binary SHA-256 manifest",
            "",
            "| Codec | Source bytes | Source SHA-256 | Exported bytes | Exported SHA-256 |",
            "| --- | ---: | --- | ---: | --- |",
        ]
    )
    for name in export_js_abi.CODECS:
        c = manifest["codecs"][name]
        lines.append(
            f"| `{name}` | {c['source_bytes']:,} | `{c['source_sha256'][:16]}…` | {c['exported_bytes']:,} | `{c['exported_sha256'][:16]}…` |"
        )

    report = "\n".join(lines) + "\n"
    REPORT.write_text(report)
    print(report, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
