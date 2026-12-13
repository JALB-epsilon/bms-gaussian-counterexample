#!/usr/bin/env python3
"""Build the Lean project and audit its assumptions using the pinned toolchain."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(*args: str) -> None:
    print("+", *args, flush=True)
    subprocess.run(list(args), cwd=ROOT, check=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="Fetch mathlib's compiled cache before building")
    parser.add_argument("--fresh", action="store_true", help="Replay the root and every imported dependency in a fresh native kernel")
    parser.add_argument("--lean4lean", type=Path, metavar="BINARY",
                        help="Run the optional Lean4Lean dependency replay driver described in lean/CHECKS.md")
    options = parser.parse_args()
    os.environ["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + os.environ.get("PATH", "")
    lake = shutil.which("lake")
    if not lake:
        raise SystemExit("Install elan first. The toolchain version is set in lean-toolchain.")
    modules = sorted(path.stem for path in (ROOT / "lean").glob("*.lean") if path.name != "KernelAudit.lean")
    audit = (ROOT / "lean" / "KernelAudit.lean").read_text(encoding="utf-8")
    declaration = re.search(r"let modules := #\[(.*?)\]", audit, re.S)
    if not modules or declaration is None:
        raise SystemExit("The declaration audit has no named modules.")
    audited = sorted(re.findall(r"\x60([A-Za-z0-9_]+)", declaration[1]))
    if audited != modules:
        raise SystemExit(f"Source inventory differs from the audit. Check {set(modules) ^ set(audited)}")
    for source in (ROOT / "lean").glob("*.lean"):
        if source.is_symlink():
            raise SystemExit(f"Symlink outside the release inventory: {source.name}")
    print(f"Found {len(modules)} audited modules.", flush=True)
    print((ROOT / "lean-toolchain").read_text().strip(), flush=True)
    if options.cache:
        run(lake, "exe", "cache", "get")
    run(lake, "env", "lean", "--version")
    run(lake, "build", "KernelAudit")
    if options.fresh:
        run(lake, "env", "leanchecker", "-v", "--fresh", "KernelAudit")
    else:
        # Batches bound the number of simultaneous library imports on laptops.
        for pos in range(0, len(modules), 6):
            run(lake, "env", "leanchecker", "-v", *modules[pos:pos+6])
    if options.lean4lean:
        run(lake, "env", str(options.lean4lean.resolve()), "KernelAudit", *modules)
    print("Build, axiom audit and kernel replay passed. See README.md for the mathematical scope.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except subprocess.CalledProcessError as exc:
        sys.exit(exc.returncode or 1)

