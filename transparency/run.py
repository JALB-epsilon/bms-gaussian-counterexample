#!/usr/bin/env python3
"""Validate the public record, check small identities and manage blinded review tasks."""
import argparse
import csv
import hashlib
import json
import re
import sys
import zipfile
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
EVIDENCE = ROOT / "lean/verification"
DIGEST = re.compile(r"[a-f0-9]{64}")
TASKS = json.loads((HERE / "tasks.json").read_text(encoding="utf-8"))
LOOKUP = {t["id"]: t for t in TASKS}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_table(name):
    with (HERE / "archive" / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def inventory():
    rows = read_table("ledger.tsv")
    work = read_table("workstreams.tsv")
    wanted = {f"W{i:04d}" for i in range(1, 1032)}
    check(len(work) == len(wanted) and {w["id"] for w in work} == wanted, "Workstream IDs")
    keys = [w["topic_key"] for w in work]
    check(keys == sorted(set(keys)), "Duplicate or unsorted topics")
    counts = Counter(w["prefix_label"] for w in work)
    check(counts == {"Astra": 197, "Gemini": 130, "Fable": 48, "Opus": 43, "Claude": 35,
                     "ChatGPT-Pro": 29, "Carbon": 22, "Codex": 4, "ChatGPT": 2, "unassigned": 521},
          "Directory prefix counts")
    for i, item in enumerate(work, 1):
        check(item["id"] == f"W{i:04d}", "Ordinal")
        kind, sha = item["sample_kind"], item["sample_sha256"]
        check((kind == "-" and sha == "-") or (kind in {"tex", "md", "py"} and DIGEST.fullmatch(sha)),
              "Invalid sample record " + str(i))
        check(int(item["notes"]) >= 0 and int(item["code"]) >= 0, "Negative count")
    check(sum(w["sample_kind"] != "-" for w in work) == 1000, "Sample coverage")
    required = set(map(str, range(1, 250))) | {"D1", "D2", "D3", "D4"}
    check(len(rows) == len(required) and {r["row"] for r in rows} == required, "Ledger IDs")
    categories = set(re.findall(r"^\| (A\d\d) \|", (HERE / "Approaches.md").read_text(encoding="utf-8"), re.M))
    check(categories == {f"A{i:02d}" for i in range(1, 28)}, "Approach headings")
    matched = 0
    for row in rows:
        check(row["approach"] in categories and DIGEST.fullmatch(row["line_sha256"]) and row["subject"],
              "Unrecognized ledger entry " + row["row"])
        if row["matched_workstreams"] != "-":
            matched += 1
            links = row["matched_workstreams"].split(",")
            check(set(links) <= wanted and links == sorted(set(links)), "Invalid ledger cross-reference")
    check(matched == 229, "Ledger linkage count")
    print(f"Historical index: {len(categories)} approaches, {len(rows)} ledger entries, "
          f"{len(work)} workstreams, {matched} linked rows.")


def manifest(path, expected):
    files = set()
    for line in path.read_text(encoding="utf-8").splitlines():
        sha, name = line.split("  ", 1)
        check(name in expected and name not in files, f"Unexpected or duplicate path {name}")
        f = ROOT / name
        check(f.is_file() and not f.is_symlink() and digest(f) == sha, "Digest mismatch for " + name)
        files.add(name)
    check(files == expected, f"Incomplete manifest {path.name}: {sorted(expected - files)}")
    return len(files)


PROOF_TAG = "manuscript-2026-12-13-r5"
GITHUB = "https://github.com/JALB-epsilon/bms-gaussian-counterexample/"


def check_project_links(article):
    """Check the version and case-sensitive local targets of manuscript links."""
    urls = re.findall(r"\\href\{(https://github\.com/[^{}]+)\}", article)
    check(urls and (r"\texttt{" + PROOF_TAG + "}") in article, "Missing proof tag")
    seen = set()
    for url in urls:
        check(url.startswith(GITHUB), "Unexpected GitHub repository " + url)
        parts = url[len(GITHUB):].split("/")
        ref = "main" if parts[2:] == ["paper"] else PROOF_TAG
        check(len(parts) >= 2 and parts[0] in {"tree", "blob"} and parts[1] == ref,
              "Wrong revision or link kind " + url)
        target = ROOT
        for part in parts[2:]:
            check(target.is_dir() and part in {p.name for p in target.iterdir()},
                  "Missing or incorrectly capitalized path in " + url)
            target = target / part
            check(not target.is_symlink(), "Symlink in " + url)
        check(target.is_file() if parts[0] == "blob" else target.is_dir(),
              "Wrong file type for " + url)
        seen.add("/".join(parts[2:]))
    required = {"", "paper", "lean", "transparency", "lean/Counterexample.lean",
                "lean/PlainStatement.lean", "lean/CircleEvidence.lean", "lean/docs/ProofMap.md",
                "lean/docs/TraceTheorem.lean", "lean/verification/statements.txt",
                "transparency/formal/NumberedLemmas.lean",
                "transparency/formal/DirectAnswer.lean", "transparency/formal/checked.txt"}
    check(required <= seen, "Missing manuscript links " + str(sorted(required - seen)))
    return len(seen)


def check_article(driver, steps, formal, names):
    """Compare the numbered LaTeX results and proof links with the Lean inventory."""
    results = (
        ("theorem", "thm:law", "theorem1", "Counterexample"),
        ("corollary", "cor:sqrt", "corollary1", "PlainStatement"),
        ("corollary", "cor:sharp", "corollary2", "PlainStatement"),
    )
    headings = re.findall(
        r"\\begin\{(theorem|corollary)\}(?:\s*\\label\{([^{}]+)\})?", steps)
    check(headings == [(kind, label) for kind, label, _, _ in results],
          "Article headings and order must match Theorem 1 and Corollaries 1 and 2")
    for kind, label, name, module in results:
        heading = r"\newtheorem{" + kind + "}{" + kind.title() + "}"
        check(heading in {s.strip() for s in driver.splitlines()}, f"Standalone numbering for {name}")
        for src in (driver, steps):
            check(not re.search(r"\\(?:setcounter|addtocounter)\{" + kind + r"\}", src),
                  f"Unexpected counter change for {name}")
        link = "/lean/" + module + r".lean}{\texttt{" + name + "}}"
        reference = "proves " + kind.title() + r"~\ref{" + label + "}"
        check(link + " " + reference in " ".join(formal.split()), f"Verification link for {name}")
        source = (ROOT / "lean" / (module + ".lean")).read_text(encoding="utf-8")
        check(re.search(r"^theorem " + name + r"\s*:", source, re.M) and
              "AbsoluteMoment.Atomic." + name in names, f"Declaration for {name}")


# Ordered by section. A single paper lemma can use several Lean declarations.
LEMMAS = (
    (2, "returns", ("AbsoluteMoment.Atomic.returns_lemma",)),
    (2, "central", ("AbsoluteMoment.Atomic.Central.central_lemma", "CentralProfile.uniform_germ")),
    (2, "side", ("AbsoluteMoment.Atomic.Side.side_lemma",)),
    (4, "power", ("BridgeAudit.independent_power",)),
    (6, "partial", ("RieszDigits.average_bounds", "RieszDigits.Blocks.layer_partial",
                    "RieszDigits.Blocks.layer_core", "RieszDigits.Blocks.early_localized",
                    "UnitTransfer.lemma6_1")),
    (8, "integer", ("IntegerError.lemma8_1",)),
    (9, "linear", ("SectionNine.Layout.linear_bound",)),
    (9, "nonlinear", ("SectionNine.Layout.origin_bound", "SectionNine.Layout.higher_bound",
                      "SectionNine.eventually_concrete", "HarmonicBounds.same_layout")),
)


def check_lemmas(driver, body, index, transcript):
    """Catch drift in numbering, label order, statement queries and recorded reports."""
    check(r"\newtheorem{lemma}{Lemma}[section]" in driver, "Check lemma numbering")
    source = re.sub(r"(?m)(?<!\\)%.*$", "", body)
    check(not re.search(r"\\(?:setcounter|addtocounter)\{(?:section|lemma)\}", source + driver),
          "Review changes to section or lemma counters")
    found = []
    for n, part in enumerate(re.split(r"\\section\s*\{", source)):
        labels = re.findall(r"\\begin\{lemma\}(?:\[[^]]*\])?\s*\\label\{lem:([^}]+)\}", part)
        check(part.count(r"\begin{lemma}") == len(labels), "Each lemma needs a label")
        found.extend((n, label) for label in labels)
    check(found == [(n, label) for n, label, _ in LEMMAS], "Review the numbered lemma list")
    names = [name for _, _, group in LEMMAS for name in group]
    queries = re.findall(r"^#check\s+(\S+)", index, re.M)
    check(queries == [name.removeprefix("AbsoluteMoment.Atomic.") for name in names],
          "Check the Lean statement index for the numbered lemmas")
    for name in names:
        check(re.search(r"^" + re.escape(name) + r"(?:\.\{|\s)", transcript, re.M),
              "Missing printed statement for " + name)
        expected = "'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        check(transcript.splitlines().count(expected) == 1, "Review the axiom report for " + name)
    print(f"Lemma index: {len(found)} numbered lemmas, {len(names)} declarations.")


ARITHMETIC = {
    "BaseChoice": ("BaseFive", ("phase_alignment", "two_jump_digits", "two_jump_coverage",
                                "three_continuations", "grouped_fractions", "digit_sum",
                                "last_digit", "mismatch_contracts", "base_five_iff")),
    "ZetaWeight": ("ZetaWeight", ("signed_weight", "Wstar_eq_zeta_two", "Wstar_eq_pi_sq",
                                  "W_zero_eq_pi_sq")),
}


def check_arithmetic(body, proof_map, transcript):
    """Match the Appendix A and Section 5 references to the recorded Lean checks."""
    prefix = GITHUB + "blob/" + PROOF_TAG + "/transparency/"
    check(prefix + "Other_bases.md}" in body, "Missing companion note")
    reports = transcript.splitlines()
    for namespace, (module, names) in ARITHMETIC.items():
        path = "formal/" + module + ".lean"
        check(prefix + path + "}" in body, "Missing arithmetic source link " + path)
        for name in names:
            full = namespace + "." + name
            check(any(path in line and name in line for line in proof_map.splitlines()),
                  "Missing proof map entry for " + full)
            row = "'" + full + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
            check(reports.count(row) == 1, "Expected one recorded axiom report for " + full)
    print("Appendix A and Section 5: digit counts, character sums, base choice and grid weights.")


def check_original_answer(transcript):
    """Require both statements and the combined native replay in the release log."""
    for theorem in ("example_in_original_units", "not_forced_gaussian"):
        name = "OriginalQuestion." + theorem
        axioms = "'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        check(transcript.splitlines().count(name + " :") == 1, "Missing type for " + name)
        check(transcript.splitlines().count(axioms) == 1, "Missing axiom report for " + name)
    check("replaying ManuscriptAudit with --fresh" in transcript.splitlines() and
          "Fresh replay of the main proof and all supplementary modules passed."
          in transcript.splitlines(), "Missing combined fresh replay record")


def check_arxiv_sources(archive, sources):
    """The upload contains exactly the tracked TeX files at its root."""
    with zipfile.ZipFile(archive) as upload:
        check(sorted(upload.namelist()) == sorted(sources), "Unexpected arXiv archive entries")
        for name, path in sources.items():
            check(upload.read(name) == path.read_bytes(), "Stale arXiv source " + name)


def evidence():
    lean = {p.relative_to(ROOT).as_posix() for p in (ROOT / "lean").glob("*.lean")}
    check(len(lean) == 193 and "lean/KernelAudit.lean" in lean, "Lean source count")
    manifest(EVIDENCE / "SOURCES.sha256", lean | {"lean-toolchain", "lakefile.toml", "lake-manifest.json"})
    manifest(EVIDENCE / "INSPECTION.sha256", {"lean/docs/ReadTheorem.lean", "lean/docs/TraceTheorem.lean",
                                               "lean/verification/statements.txt",
                                               "lean/verification/dependencies.txt"})
    supplementary = {p.relative_to(ROOT).as_posix() for p in (HERE / "formal").glob("*.lean")}
    manifest(EVIDENCE / "SUPPLEMENT.sha256", supplementary |
             {"transparency/formal/check.py", "transparency/formal/checked.txt"})
    paper = {p.relative_to(ROOT).as_posix() for p in (ROOT / "paper").glob("*.tex")}
    main = (ROOT / "paper/paper.tex").read_text(encoding="utf-8")
    check(main.startswith("\\pdfoutput=1\n"), "Select pdfLaTeX output on line one")
    inputs = re.findall(r"\\input\{([^{}]+\.tex)\}", main)
    check(len(inputs) == 15 and inputs == sorted(inputs) and
          all(name.startswith(f"{i:02d}_") for i, name in enumerate(inputs)), "Numbered inputs")
    check({"paper/" + name for name in inputs} | {"paper/paper.tex"} == paper, "Paper source list")
    manifest(EVIDENCE / "PAPER.sha256", paper | {"paper/paper.pdf", "paper/paper-arxiv.zip"})
    check_arxiv_sources(ROOT / "paper/paper-arxiv.zip", {Path(f).name: ROOT / f for f in paper})
    names = (EVIDENCE / "public-theorems.txt").read_text(encoding="utf-8").splitlines()
    report = json.loads((EVIDENCE / "coverage.json").read_text(encoding="utf-8"))
    sys.path.insert(0, str(ROOT / "lean/tools"))
    try:
        from external import check_roots
        check_roots(names)
    finally:
        sys.path.pop(0)
    check(len(names) == len(set(names)) == report["requested_roots"] == report["exported_roots"] == 3282,
          "Theorem coverage")
    steps = (ROOT / "paper/02_Step_law.tex").read_text(encoding="utf-8")
    formal = (ROOT / "paper/12_Formal_verification.tex").read_text(encoding="utf-8")
    check_article(main, steps, formal, names)
    body = "\n".join((ROOT / "paper" / f).read_text(encoding="utf-8") for f in inputs)
    transcript = (HERE / "formal/checked.txt").read_text(encoding="utf-8")
    check_original_answer(transcript)
    check_arithmetic(body, (ROOT / "lean/docs/ProofMap.md").read_text(encoding="utf-8"), transcript)
    check_lemmas(main, body, (HERE / "formal/NumberedLemmas.lean").read_text(encoding="utf-8"),
                 transcript)
    targets = check_project_links(main + body)
    print(f"Manuscript: {targets} GitHub targets, proof at {PROOF_TAG}, paper on main.")
    check(DIGEST.fullmatch(report["sha256"]), "Invalid export digest")
    print(f"Release: {len(lean)} Lean source files, {len(inputs)} LaTeX parts, {len(names)} recorded roots.")
    print("This checks the recorded inventory. Run verify.py for a fresh Lean kernel replay.")


def arithmetic():
    # In the cyclotomic ring, reduce each monomial modulo
    # Φ_{5^s}(X) = 1 + X^d + ... + X^(4d), d = 5^(s-1).
    for s in range(1, 4):
        m = 5**s
        d = m // 5
        for y in range(m):
            coeff = [0] * m
            for u in range(m):
                if u % 5:
                    coeff[(y*u) % m] += 1
            for j in range(d):
                for a in range(4):
                    coeff[a*d + j] -= coeff[4*d + j]
            actual = Q(coeff[0], 4*d)
            expected = Q(5*int(y % m == 0) - int(y % d == 0), 4)
            check(not any(coeff[1:4*d]) and actual == expected, "Unit average")
    for n in range(1, 33):
        values = [n*g-r for g in range(-4, 5) for r in range(n)]
        check(sorted(values) == list(range(-5*n+1, 4*n+1)), "Sampling grid")
    # Constant and linear coefficients of the affine exponent, represented by j=0 and j=1.
    for j in (0, 1):
        J = 2*j + Q(1, 2)
        L, B, alpha = 2 + J/2, 10*j + 16, 4*j + 5
        check(L + J - Q(B-alpha-1, 2) == Q(-9, 4), "Tail margin")
    check(Q(-3, 8) - Q(1, 8) == Q(-1, 2) and Q(7, 8) + Q(1, 8) == 1, "Exponential exponents")
    print("Finite checks: unit averages modulo 5, 25 and 125, sampling grids and two exponent identities.")


def tasks():
    check(len(TASKS) == 18 and list(LOOKUP) == [f"B{i:02d}" for i in range(len(TASKS))], "Task IDs")
    for t in TASKS:
        check(t["mode"] in {"isolation", "paper", "repository"} and t["prompt"].strip(), "Task prompt")
        check(len(t["criteria"]) == 3 and all(c.strip() for c in t["criteria"]), "Task rubric")
        check((ROOT / t["reference"]).is_file(), "Task reference " + t["id"])
    print(f"Review set: {len(TASKS)} prompts with three criteria each.")

def rubric(task):
    return {
        "id": task["id"], "mode": task["mode"],
        "prompt_sha256": hashlib.sha256((task["prompt"] + "\n").encode("utf-8")).hexdigest(),
        "snapshot": "", "system": "", "budget": "", "tools_and_materials": "",
        "response_sha256": "", "reviewer": "",
        "marks": [{"criterion": c, "pass": None, "evidence": ""} for c in task["criteria"]],
        "unresolved_issues": "",
    }


def score(path):
    r = json.loads(path.read_text(encoding="utf-8"))
    task = LOOKUP[r["id"]]
    blank = rubric(task)
    for key in ("id", "mode", "prompt_sha256"):
        check(r[key] == blank[key], "Mismatched task " + key)
    for key in ("snapshot", "system", "budget", "tools_and_materials", "reviewer"):
        check(isinstance(r[key], str) and r[key].strip(), "Supply " + key)
    check(DIGEST.fullmatch(r["response_sha256"]), "Invalid response SHA-256")
    check(len(r["marks"]) == 3, "Wrong number of marks")
    for mark, standard in zip(r["marks"], blank["marks"]):
        check(mark["criterion"] == standard["criterion"], "Changed criterion")
        check(type(mark["pass"]) is bool and isinstance(mark["evidence"], str) and mark["evidence"].strip(),
              "Each mark needs a Boolean and evidence")
    total = sum(m["pass"] for m in r["marks"])
    print(f"{task['id']} ({task['mode']}): reviewer awarded {total}/3 criteria. "
          "This is a review record, not a formal proof.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    opts = p.add_mutually_exclusive_group()
    opts.add_argument("--prompt", choices=LOOKUP, help="Print just one task, with no rubric or filenames")
    opts.add_argument("--rubric", choices=LOOKUP, help="Print a reviewer form for one answer")
    opts.add_argument("--score", type=Path, help="Validate and total one human-marked form")
    args = p.parse_args()
    if args.prompt:
        print(LOOKUP[args.prompt]["prompt"])
    elif args.rubric:
        print(json.dumps(rubric(LOOKUP[args.rubric]), ensure_ascii=False, indent=2))
    elif args.score:
        score(args.score)
    else:
        inventory()
        tasks()
        arithmetic()
        evidence()


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError) as exc:
        sys.exit(f"Check failed: {exc}")
