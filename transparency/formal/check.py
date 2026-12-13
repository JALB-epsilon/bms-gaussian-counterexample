#!/usr/bin/env python3
"""Build and replay supplementary checks against the pinned proof."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODULES = (
    "FinalTarget", "CheckFinal", "SumLaws", "FinalPower", "CentralLimit",
    "RealMoments", "CentralWalk", "BaseFive", "ZetaWeight", "GaussianMoments",
    "IntegerError", "DirectAnswer", "UniformGerm", "UnitTransfer", "CommonLayout",
    "NumberedLemmas",
)
REQUIRED = (
    "pathSpaceTransfer",
    "semanticCrosscheck",
    "AbsoluteMoment.Atomic.PaperLaw.sum_atom_zero",
    "AbsoluteMoment.Atomic.PaperLaw.sum_concentrated",
    "AbsoluteMoment.Atomic.PaperLaw.sum_mutuallySingular",
    "AbsoluteMoment.Atomic.theorem1_sum_laws",
    "BridgeAudit.independent_power",
    "BridgeAudit.multiplier_even",
    "CentralLimit.profile_loss",
    "CentralLimit.mass_limit",
    "CentralLimit.central_limit",
    "CentralLimit.central_asymptotics",
    "CentralWalk.walk_asymptotics",
    "BaseChoice.phase_alignment",
    "BaseChoice.two_jump_digits",
    "BaseChoice.two_jump_coverage",
    "BaseChoice.three_continuations",
    "BaseChoice.grouped_fractions",
    "BaseChoice.digit_sum",
    "BaseChoice.last_digit",
    "BaseChoice.mismatch_contracts",
    "BaseChoice.base_five_iff",
    "ZetaWeight.signed_weight",
    "ZetaWeight.Wstar_eq_zeta_two",
    "ZetaWeight.Wstar_eq_pi_sq",
    "ZetaWeight.W_zero_eq_pi_sq",
    "AbsoluteMoment.Atomic.standard_moment_value",
    "AbsoluteMoment.Atomic.PaperLaw.explicit_moments",
    "AbsoluteMoment.Atomic.theorem1_explicit",
    "CentralWalk.theorem1_real_moments",
    "AbsoluteMoment.Atomic.returns_lemma",
    "AbsoluteMoment.Atomic.Central.central_lemma",
    "AbsoluteMoment.Atomic.Side.side_lemma",
    "RieszDigits.average_bounds",
    "RieszDigits.Blocks.layer_partial",
    "RieszDigits.Blocks.layer_core",
    "RieszDigits.Blocks.early_localized",
    "SectionNine.Layout.linear_bound",
    "SectionNine.Layout.origin_bound",
    "SectionNine.Layout.higher_bound",
    "SectionNine.eventually_concrete",
    "IntegerError.lemma8_1",
    "AbsoluteMoment.Atomic.Decay.real_moments",
    "OriginalQuestion.example_in_original_units",
    "OriginalQuestion.not_forced_gaussian",
    "CentralProfile.uniform_germ",
    "UnitTransfer.layer_transfer",
    "UnitTransfer.early_unit",
    "UnitTransfer.lemma6_1",
    "HarmonicBounds.same_layout",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="Replay the complete proof and all supplements together from scratch.")
    args = parser.parse_args()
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
    if args.fresh:
        imports.add("KernelAudit")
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
            lines = [s for s in reports if s.startswith("'" + name + "' depends on axioms:")]
            if len(lines) != 1:
                raise SystemExit("Expected one axiom report for " + name)
            axioms = set(lines[0].split("depends on axioms:", 1)[1].strip(" []").split(", "))
            if not axioms <= {"propext", "Quot.sound", "Classical.choice"}:
                raise SystemExit("Unexpected axioms for " + name)
        subprocess.run(["leanchecker", "-v", *MODULES], check=True, env=env, cwd=ROOT)
        if args.fresh:
            root = Path(folder) / "ManuscriptAudit.lean"
            root.write_text("import KernelAudit\n" + "".join(f"import {m}\n" for m in MODULES),
                            encoding="utf-8")
            subprocess.run(["lean", "-R", folder, "-o", str(root.with_suffix(".olean")), str(root)],
                           cwd=ROOT, env=env, check=True)
            subprocess.run(["leanchecker", "-v", "--fresh", "ManuscriptAudit"],
                           cwd=ROOT, env=env, check=True)
            print("Fresh replay of the main proof and all supplementary modules passed.")
    print(f"All {len(MODULES)} supplementary modules and {len(REQUIRED)} axiom reports passed.")


if __name__ == "__main__":
    main()
