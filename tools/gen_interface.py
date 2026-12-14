#!/usr/bin/env python3
"""Regenerate checked-in `.holi` theory interfaces in dependency order.

    python3 tools/gen_interface.py wasm logic
    python3 tools/gen_interface.py compcert/common/lib compcert/common/common
    python3 tools/gen_interface.py --all
"""
import argparse
from contextlib import ExitStack
from pathlib import Path
import resource
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]

# (package_dir, theory_name, kind)
# kind is:
#   "compcert": port.store + port.aliases() -> interface_aliases
#   "store":    store + export_meta()       -> interface_meta
#   "logic":    logic_store + export_meta() -> interface_meta
#   "ext":      extension()                 -> interface_meta
SPECS = (
    ("coind", "Coinduction", "store"),
    ("wasm", "WasmCert", "wasm"),
    ("logic", "WasmLogic", "logic"),
    ("crc32", "crc32", "ext"),
    ("tlsf", "tlsf", "ext"),
    ("compcert/common/lib", "CompCert/lib", "compcert"),
    ("compcert/common/common", "CompCert/common", "compcert"),
    ("compcert/common/cminor", "CompCert/cminor", "compcert"),
    ("compcert/common/cfrontend", "CompCert/cfrontend", "compcert"),
    ("compcert/backend", "CompCert/backend", "compcert"),
)
SPEC_BY_PACKAGE = {pkg: (theory, kind) for pkg, theory, kind in SPECS}


def export_test_source(theory, kind):
    if kind == "compcert":
        return f"""///|
test "export theory interface" {{
  @theory.force_prove("{theory}")
  load()
  @testkit.check_axioms()
  println("BEGIN_HOLI")
  println(port.store.export_interface())
  println("BEGIN_SIDE")
  println(port.aliases())
  println("END_SIDE")
}}
"""
    if kind == "store":
        return f"""///|
test "export theory interface" {{
  @theory.force_prove("{theory}")
  load()
  @testkit.check_axioms()
  println("BEGIN_HOLI")
  println(store.export_interface())
  println("BEGIN_SIDE")
  println(export_meta())
  println("END_SIDE")
}}
"""
    if kind == "wasm":
        return f"""///|
test "export theory interface" {{
  @theory.force_prove("{theory}")
  load()
  @testkit.check_axioms()
  println("BEGIN_HOLI")
  println(wasm_store.export_interface())
  println("BEGIN_SIDE")
  println(export_meta())
  println("END_SIDE")
}}
"""
    if kind == "logic":
        return f"""///|
test "export theory interface" {{
  @theory.force_prove("{theory}")
  load()
  @testkit.check_axioms()
  println("BEGIN_HOLI")
  println(logic_store.export_interface())
  println("BEGIN_SIDE")
  println(export_meta())
  println("END_SIDE")
}}
"""
    if kind == "ext":
        return f"""///|
test "export theory interface" {{
  @theory.force_prove("{theory}")
  let ext = extension()
  @testkit.check_axioms()
  println("BEGIN_HOLI")
  println(ext.export_interface())
  println("BEGIN_SIDE")
  println(ext.export_meta())
  println("END_SIDE")
}}
"""
    raise ValueError(f"unknown kind: {kind}")


def export(package):
    theory, kind = SPEC_BY_PACKAGE[package]
    directory = ROOT / package
    command = [
        "moon", "test", package, "--target", "wasm-gc", "-j", "1",
        "--filter", "export theory interface",
    ]
    # macOS can cap Python's own stack below the shell's hard limit.
    # Raise the soft limit only in the subprocess that runs the proofs.
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    limit = 65520 if hard == resource.RLIM_INFINITY else min(65520, hard // 1024)
    if soft != resource.RLIM_INFINITY and soft < limit * 1024:
        command = ["/bin/sh", "-c", f'ulimit -S -s {limit} && exec "$@"', "sh", *command]
    side_name = "interface_aliases" if kind == "compcert" else "interface_meta"
    with ExitStack() as files:
        def temporary_source(suffix, text):
            source = files.enter_context(tempfile.NamedTemporaryFile(
                mode="w", dir=directory, prefix="holi_", suffix=suffix, encoding="utf-8"
            ))
            source.write(text)
            source.flush()

        # Bootstrap a missing generated file. The proof path ignores the sidecar.
        if not (directory / "interface.mbt").exists():
            temporary_source(".mbt", f'///|\nlet {side_name} : String = ""\n')
        temporary_source("_wbtest.mbt", export_test_source(theory, kind))
        result = subprocess.run(
            command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            encoding="utf-8",
        )
    _, start, body = result.stdout.partition("BEGIN_HOLI\n")
    interface, mid, body = body.partition("\nBEGIN_SIDE\n")
    side, end, _ = body.partition("\nEND_SIDE\n")
    if result.returncode or not (start and mid and end and interface):
        raise SystemExit(f"{package}: export failed\n{result.stdout[-4000:]}")
    return interface, side


def literal(text):
    if text == "":
        return '  ""'
    # Very large datatype distinctness theorems exceed MoonBit's column
    # limit. Split only those lines and join without inserting a newline.
    parts = [[]]
    for line in text.split("\n"):
        while len(line) > 60000:
            cut = 60000
            while line[cut - 1].isspace():
                cut -= 1
            parts[-1].append(line[:cut])
            parts.append([])
            line = line[cut:]
        parts[-1].append(line)
    if len(parts) == 1:
        return "\n".join("  #|" + line for line in parts[0])
    chunks = ["\n".join("      #|" + line for line in part) for part in parts]
    return "  [\n    (\n" + "\n    ),\n    (\n".join(chunks) + "\n    ),\n  ].join(\"\")"


def generate(package):
    theory, kind = SPEC_BY_PACKAGE[package]
    interface, side = export(package)
    if kind == "compcert":
        side_doc = "/// Type abbreviations are local to CertiMoon."
        side_name = "interface_aliases"
        reg_target = "port.store.theory()"
    else:
        side_doc = "/// Listing metadata is local to CertiMoon."
        side_name = "interface_meta"
        reg_target = f'"{theory}"'
    source = f"""// Generated by python3 tools/gen_interface.py {package}

///|
pub let theory_interface : String =
{literal(interface)}

///|
{side_doc}
let {side_name} : String =
{literal(side)}

///|
fn init {{
  @theory.register_interface({reg_target}, theory_interface)
}}
"""
    output = ROOT / package / "interface.mbt"
    if not output.exists() or output.read_text(encoding="utf-8") != source:
        output.write_text(source, encoding="utf-8")
    print(
        f"{package}/interface.mbt: {len(interface.encode()):,} interface bytes, "
        f"{len(side.encode()):,} metadata bytes",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", nargs="*", type=Path)
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    if args.all == bool(args.packages):
        parser.error("specify package directories or --all")
    packages = [pkg for pkg, _, _ in SPECS]
    selected = {p.resolve() for p in args.packages}
    if selected.difference(ROOT / p for p in packages):
        parser.error("expected one of " + ", ".join(packages))
    for package in packages:
        if args.all or ROOT / package in selected:
            generate(package)


if __name__ == "__main__":
    main()
