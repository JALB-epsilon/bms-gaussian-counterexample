#!/usr/bin/env python3
"""Reindex project labels and hashes for a custodian of the earlier research notes.

This optional provenance check needs the original research tree. The released
benchmark runner, mathematical checks, and Lean build use no private files.
No content of the notes or logs is copied to the public tables.
"""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROUTES = HERE / "ledger.tsv"
TAGS = {"astra":"Astra", "astra2":"Astra", "chatgpt":"ChatGPT", "chatgptpro":"ChatGPT-Pro",
        "chatgptpro2":"ChatGPT-Pro", "fable":"Fable", "claude":"Claude",
        "claude2":"Claude", "claude3":"Claude", "opus":"Opus", "carbon":"Carbon",
        "gemini":"Gemini", "neon":"Neon", "codex":"Codex"}
NAME = re.compile(r"[A-Za-z0-9_-]+")
DENY = re.compile(r"secret|token|passwd|credential|[a-f0-9]{16}", re.I)
IGNORE = re.compile(r"(?:^\.|inbox|^message|^prompt|^next_runs|^task|^chat_|^transcript|^run_|handover|^plan|passwd|credential|secret|sensitive|^index|agent[s]?\.md|^start_here|^\w+\.last\.|^\w+\.out\.)",re.I)
SUFFIX = {".tex", ".md", ".py", ".lean", ".smt2"}
FIELDS = ["id", "topic_key", "prefix_label", "notes", "code", "sample_kind", "sample_sha256"]


def write_tsv(out, fields, data):
    with out.open("w", encoding="utf-8", newline="") as h:
        w = csv.writer(h, delimiter="\t", lineterminator="\n")
        w.writerow(fields)
        w.writerows(data)


def hash_text(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def record(d, i):
    if not NAME.fullmatch(d.name) or DENY.search(d.name):
        raise ValueError("Review folder names before regenerating public metadata.")
    tag = TAGS.get(d.name.partition("_")[0].lower(), "unassigned")
    files = sorted([f for f in d.iterdir() if f.is_file() and not f.is_symlink()
                    and f.suffix.lower() in SUFFIX and not IGNORE.search(f.name)],
                   key=lambda f: (f.suffix.lower() not in (".md", ".tex"),
                                  f.name.lower() not in ("report.md","proof.md","note.md","results.md"),
                                  f.name))
    notes = sum(f.suffix.lower() in (".md",".tex") for f in files)
    kind = files[0].suffix.lower().lstrip(".") if files else "-"
    sig = hashlib.sha256(files[0].read_bytes()).hexdigest() if files else "-"
    return [f"W{i:04d}", d.name, tag, notes, len(files)-notes, kind, sig]


def generate(source, destination, annotations):
    dirs = sorted((d for d in source.iterdir() if d.is_dir() and not d.is_symlink()
                   and not d.name.startswith(".")), key=lambda d: d.name)
    records = [record(d,i) for i,d in enumerate(dirs,1)]
    write_tsv(destination / "workstreams.tsv", FIELDS, records)
    keys = {r[1]:r[0] for r in records}
    doc = (source / "coordination_round25" / "LEDGER.md").read_text(encoding="utf-8")
    lines = {}
    for line in doc.splitlines():
        match = re.match(r"^\|\s*(D?[0-9]+)\s*\|",line)
        if match:
            if match[1] in lines:
                raise ValueError("Duplicate ledger ID")
            lines[match[1]]=line
    if len(annotations) != len(lines) or {row[0] for row in annotations} != set(lines):
        raise ValueError("Ledger annotations and source rows differ.")
    data = []
    for number, family, topic in annotations:
        line = lines[number]
        tokens = set(re.findall(r"[A-Za-z0-9_-]+",line))
        refs = sorted(keys[k] for k in tokens if k in keys and "_" in k)
        data.append((number,family,topic,",".join(refs) or "-",hash_text(line)))
    write_tsv(destination / "ledger.tsv", ["row","approach","subject","matched_workstreams","line_sha256"], data)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("research", type=Path, help="Original project research directory")
    args = p.parse_args()
    with ROUTES.open(encoding="utf-8") as h:
        annotations = [r[:3] for r in list(csv.reader(h,delimiter="\t"))[1:]]
    with tempfile.TemporaryDirectory() as tmp:
        generate(args.research, Path(tmp), annotations)
        for key in ("workstreams.tsv","ledger.tsv"):
            if (Path(tmp) / key).read_bytes() != (HERE / key).read_bytes():
                sys.exit(f"Snapshot differs from {key}.")
    print("Directory labels, samples, links and source-row hashes match the archive.")


if __name__ == "__main__":
    main()
