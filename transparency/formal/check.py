#!/usr/bin/env python3
"""Build and replay supplementary checks against the pinned proof."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODULES = (
    "FinalTarget", "CheckFinal", "SumLaws", "FinalPower", "CentralLimit",
    "CentralWalk", "BaseFive", "ZetaWeight", "GaussianMoments",
)
REQUIRED = (
    "pathSpaceTransfer", "semanticCrosscheck", "independent_power", "multiplier_even",
    "base_five_iff", "Wstar_eq_zeta_two", "Wstar_eq_pi_sq", "W_zero_eq_pi_sq",
    "sum_atom_zero", "sum_concentrated", "sum_mutuallySingular", "theorem1_sum_laws",
    "profile_loss", "mass_limit", "central_limit", "central_asymptotics", "walk_asymptotics",
    "standard_moment_value", "explicit_moments", "theorem1_explicit",
)


def main():
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
    sources = {file.stem for file in HERE.glob("*.lean")}
    if sources != set(MODULES) or len(MODULES) != len(sources):
        raise SystemExit(f"Check the supplementary source inventory: {sources ^ set(MODULES)}")
    if not shutil.which("lake"):
        raise SystemExit("Install elan and the pinned toolchain first.")
    imports = {
        line.split()[1] for name in MODULES
        for line in (HERE / (name + ".lean")).read_text(encoding="utf-8").splitlines()
        if line.startswith("import ") and line.split()[1] not in sources
        and not line.split()[1].startswith(("Lean.", "Init."))
    }
    subprocess.run(["lake", "build", *sorted(imports)], check=True, cwd=ROOT,
                   stdout=subprocess.DEVNULL)
    deps = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   text=True, cwd=ROOT).strip()
    with tempfile.TemporaryDirectory() as folder:
        env = dict(os.environ, LEAN_PATH=folder + os.pathsep + deps)
        reports = []
        for name in MODULES:
            target = Path(folder) / (name + ".olean")
            proc = subprocess.run(["lean", "-R", str(HERE), "-o", str(target),
                                   str(HERE / (name + ".lean"))], text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env, cwd=ROOT)
            if proc.stdout:
                print(proc.stdout.rstrip(), flush=True)
            proc.check_returncode()
            reports.extend(line for line in proc.stdout.splitlines() if "depends on axioms:" in line)
        if len(reports) != len(REQUIRED):
            raise SystemExit("Unexpected number of axiom reports.")
        for name in REQUIRED:
            lines = [s for s in reports if name + "'" in s]
            if len(lines) != 1:
                raise SystemExit("Expected one axiom report for " + name)
            axioms = set(lines[0].split("depends on axioms:", 1)[1].strip(" []").split(", "))
            if not axioms <= {"propext", "Quot.sound", "Classical.choice"}:
                raise SystemExit("Unexpected axioms for " + name)
        subprocess.run(["leanchecker", "-v", *MODULES], check=True, env=env, cwd=ROOT)
    print("All supplementary checks passed. Modules replayed against their imports.")


if __name__ == "__main__":
    main()
