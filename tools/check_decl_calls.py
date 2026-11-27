#!/usr/bin/env python3
"""Check that proofs call the PART_MATCH-safe wrappers in package decl.

hol_light's matching rules and tactics (MATCH_MP_TAC, REWRITE_TAC, SIMP_TAC,
MESON_TAC, ...) refuse a polymorphic lemma that a conditional check supplied
as an assumption, once the match instantiates its type. `@decl` has a
wrapper of the same name for each of them, which is exactly the hol_light
function outside a check. This script reports every direct call from the
proof packages (tests excluded); with --fix it renames them to `@decl.*`.

Usage: python3 tools/check_decl_calls.py [--fix] [DIR ...]
"""
import pathlib
import re
import sys

WRAPPED = {
    "tactics": ["match_mp_tac", "match_accept_tac", "prove"],
    "drule": ["match_mp"],
    "simp": [
        "rewrite_tac", "asm_rewrite_tac", "pure_rewrite_tac",
        "once_rewrite_tac", "pure_once_rewrite_tac",
        "rewrite_conv", "pure_rewrite_conv", "once_rewrite_conv",
        "pure_once_rewrite_conv", "rewr_conv",
        "rewrite_rule", "pure_rewrite_rule", "once_rewrite_rule",
        "simp_tac", "asm_simp_tac", "simp_rule",
    ],
    "meson": ["meson_tac", "asm_meson_tac"],
}

PATTERN = re.compile(
    r"@(" + "|".join(WRAPPED) + r")\.("
    + "|".join(sorted({f for fs in WRAPPED.values() for f in fs}, key=len, reverse=True))
    + r")\b"
)

DEFAULT_DIRS = ["wasm", "logic", "tlsf", "compcert"]


def direct_calls(text):
    """(offset, package, function) of each direct call in `text`."""
    for m in PATTERN.finditer(text):
        if m.group(2) in WRAPPED[m.group(1)]:
            yield m


def sources(root, dirs):
    for d in dirs:
        for path in sorted((root / d).rglob("*.mbt")):
            name = path.name
            if name.endswith("_test.mbt") or name.endswith("_wbtest.mbt"):
                continue
            yield path


def main(argv):
    fix = "--fix" in argv
    dirs = [a for a in argv if not a.startswith("--")] or DEFAULT_DIRS
    root = pathlib.Path(__file__).resolve().parent.parent
    found = 0
    for path in sources(root, dirs):
        text = path.read_text()
        calls = list(direct_calls(text))
        if not calls:
            continue
        found += len(calls)
        if fix:
            out, last = [], 0
            for m in calls:
                out.append(text[last:m.start()])
                out.append("@decl." + m.group(2))
                last = m.end()
            out.append(text[last:])
            path.write_text("".join(out))
        else:
            for m in calls:
                line = text.count("\n", 0, m.start()) + 1
                rel = path.relative_to(root)
                print(f"{rel}:{line}: {m.group(0)} (use @decl.{m.group(2)})")
    if fix:
        print(f"renamed {found} direct calls")
        return 0
    if found:
        print(f"{found} direct calls; run with --fix to rename them")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
