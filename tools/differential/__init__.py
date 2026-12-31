"""Run release Wasm differential suites in the order given, or all by default."""

import argparse
from importlib import import_module
from pathlib import Path

from wasm_harness import CODECS


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suites", nargs="*", metavar="SUITE", help=", ".join(CODECS))
    parser.add_argument("--list", action="store_true", help="list suites and exit")
    parser.add_argument("--only", metavar="SUITES", help="comma-separated suite names")
    parser.add_argument("--wasm", type=Path, help="override the binary for crc32, flate, zlib or gzip")
    args = parser.parse_args(argv)

    if args.only is not None and args.suites:
        parser.error("use either positional suites or --only")
    selected = args.suites
    if args.only is not None:
        selected = [name.strip() for name in args.only.split(",")]
    for name in selected:
        if name not in CODECS:
            parser.error(f"unknown suite {name!r} (choose from {', '.join(CODECS)})")

    if args.list:
        if selected or args.wasm:
            parser.error("--list cannot be combined with suite selection or --wasm")
        print(*CODECS, sep="\n")
        return

    if args.wasm and (len(selected) != 1 or selected[0] not in ("crc32", "flate", "zlib", "gzip")):
        parser.error("--wasm requires a single crc32, flate, zlib or gzip suite")
    for name in selected or CODECS:
        print(f"== {name} ==", flush=True)
        suite = import_module(f".{name}", __name__)
        if args.wasm:
            suite.run(args.wasm)
        else:
            suite.run()
