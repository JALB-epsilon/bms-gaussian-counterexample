#!/usr/bin/env python3
"""Export every public theorem from the audited modules and check its dependency closure."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def run(*args, **kwargs):
    return subprocess.run([str(a) for a in args], cwd=ROOT, check=True, **kwargs)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--exporter", type=Path, required=True, help="Pinned lean4export executable")
    p.add_argument("--bin-dir", type=Path, required=True, help="Directory containing nanoda_bin, con-ron and con-leche")
    p.add_argument("--out", type=Path, required=True, help="New output directory for a large export and logs")
    args = p.parse_args()
    path = args.out.expanduser().resolve()
    bins = args.bin_dir.expanduser().resolve()
    exporter = args.exporter.expanduser().resolve()
    for binary in [exporter, *(bins / n for n in ("nanoda_bin", "con-ron", "con-leche"))]:
        if not binary.is_file() or not os.access(binary, os.X_OK):
            raise SystemExit(f"Missing executable {binary}")
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ.get("PATH", "")
    path.mkdir(parents=True, exist_ok=False)
    audit = (ROOT / "KernelAudit.lean").read_text()
    match = re.search(r"let modules := (#\[.*?\])", audit, re.S)
    if not match:
        raise SystemExit("No audit module list.")
    run("lake", "build", "KernelAudit")
    source = (ROOT / "tools/Roots.lean.in").read_text().replace("@MODULES@", match[1])
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / "PublicTheorems.lean"
        script.write_text(source)
        output = run("lake", "env", "lean", script, stdout=subprocess.PIPE, text=True).stdout
    names = output.splitlines()
    if (not names or len(names) != len(set(names)) or
            any(not n or any(c.isspace() for c in n) or ":" in n for n in names)):
        raise SystemExit("Unexpected output from public theorem enumeration.")
    for root in ("theorem11_of_harmonics", "theorem11_of_band_estimates"):
        if "AbsoluteMoment.Atomic." + root not in names:
            raise SystemExit(f"Missing root {root}")
    (path / "theorems.txt").write_text(output)
    print(f"Exporting {len(names)} public theorems and dependencies.", flush=True)
    ndjson = path / "theorems.ndjson"
    with ndjson.open("wb") as out:
        run("lake", "env", exporter, "KernelAudit", "--", *names, stdout=out)
    with ndjson.open("rb") as stream:
        print(stream.readline().decode().strip(), flush=True)
    config = {
        "export_file_path": str(ndjson),
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True,
        "pp_to_stdout": True, "print_success_message": True,
    }
    config_path = path / "nanoda.json"
    config_path.write_text(json.dumps(config, indent=2))
    os.environ["CON_LECHE_VERBOSE"] = "1"
    for tool in ("nanoda_bin", "con-ron", "con-leche"):
        flags = [config_path] if tool == "nanoda_bin" else ["--verified", "--jobs=3", "--progress=40000", ndjson]
        print(f"Checking with {tool}", flush=True)
        with (path / f"{tool}.txt").open("wb") as log:
            run(bins / tool, *flags, stdout=log, stderr=subprocess.STDOUT)
        print((path / f"{tool}.txt").read_text().splitlines()[-1], flush=True)
    print("All three readers accepted the public-theorem export.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        sys.exit(exc.returncode or 1)

