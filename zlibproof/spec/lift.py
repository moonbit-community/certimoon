"""Regenerate or check zlibproof/spec/lifted.mbt using hol-light.mbt's tools/lift."""

import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
HOL_LIGHT = ROOT.parent / "hol-light.mbt"
SPEC = ROOT / "zlibproof" / "spec"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="fail if lifted.mbt is stale"
    )
    args = parser.parse_args()
    sources = sorted(
        p
        for p in (SPEC / "internal" / "model").glob("*.mbt")
        if not p.name.endswith("_test.mbt") and not p.name.endswith("_wbtest.mbt")
    )
    cmd = [
        "moon",
        "-C",
        str(HOL_LIGHT),
        "run",
        "tools/lift",
        "--",
        "--mode",
        "certimoon",
        "--private",
        "--prefix",
        "",
        "--source-root",
        str(ROOT),
        "-o",
        str(SPEC / "lifted.mbt"),
    ]
    if args.check:
        cmd.append("--check")
    cmd.extend(str(p) for p in sources)
    res = subprocess.run(cmd)
    return res.returncode


if __name__ == "__main__":
    sys.exit(main())
