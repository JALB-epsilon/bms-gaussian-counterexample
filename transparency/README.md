# Research record and reproducibility

[Paper](../paper/paper.pdf) · [Proof](../lean/README.md) · [Development](Development.md) · [Approaches](Approaches.md) · [Archive index](archive/README.md) · [Review tasks](tasks.json)

The central question is whether one fixed non-Gaussian step law can give $\mathbb E|S_n|=\sqrt n$ at every positive integer time. This record covers the search for such a law and the arguments that preceded the final construction.

## Routes through the problem

Start with [Development](Development.md) for the mathematical decisions and [Approaches](Approaches.md) for the 27 families of arguments. The account distinguishes the obstruction to a proposed proof from a proof that the route cannot work. It identifies where earlier estimates need additional hypotheses and where a restricted theorem still applies.

| Material | What it records |
|---|---|
| [Ledger](archive/ledger.tsv) | All 249 numbered entries and four diagnostic entries of the recorded ledger, grouped by mathematical approach. Each row has an editorial description, source fingerprint and available workstream matches. |
| [Workstreams](archive/workstreams.tsv) | 1,031 recorded directories. The table includes topic keys, explicit prefix labels, file counts and 1,000 sample fingerprints. |
| [Provenance](archive/README.md) | Identification rules and limits of attribution. The model credits are the author’s account. Directory labels alone do not establish who solved a problem. |
| [Other prime grids](Other_bases.md) | Mathematical extension and [finite checks](check_bases.py). The main Lean proof fixes base five. |
| [Supplementary formal checks](formal/README.md) | The explicit Gaussian moments, the path-space statement, singularity of every sum, the central asymptotics, a direct assembly of the power law, the choice of base and the inverse-square weights. |
| [Verification results](../lean/verification/RESULTS.md) | Source inventory, assumptions, exported theorem coverage, kernel replays and scope. |

The archive is a retrospective index of the available work. It includes unsuccessful approaches and corrections. It contains mathematical summaries and public evidence. It cannot recover every agent invocation, the exact model for every entry or a controlled performance comparison. The checks below run without access to the underlying private research directories.

## Reproduction

Run these commands from the root of the checkout with Python 3.9 or later.

```sh
python3 transparency/run.py
python3 lean/tools/test_external.py
python3 transparency/test_article.py
```

The first command checks the inventory, ledger links, task references, source manifests and recorded root counts. It matches the three numbered statements in Section 2.1 and proof links in the article to the Lean declarations and public theorem list. It checks small unit averages by exact cyclotomic arithmetic, finite sampling grids and the exponent calculations. The second command tests whether incomplete exports are detected. The third tests changes to the theorem and corollary counters, labels, proof links and exported names. For an actual proof replay, run the [Lean procedures](../lean/CHECKS.md).

```sh
python3 verify.py --cache --fresh
python3 transparency/check_bases.py
python3 transparency/formal/check.py --fresh
```

## Benchmark protocol

[The 18 prompts](tasks.json) have three criteria each. These tasks were designed after the proof. They are available for prospective assessment, with no historical scores assigned to the systems involved in the project.

| IDs | Inputs allowed |
|---|---|
| B00 | Original problem alone, in a fresh session. |
| B01–B10 | One self-contained mathematical problem per fresh session. |
| B11–B13 | The specified task and the [article](../paper/paper.pdf). |
| B14–B17 | The specified task, paper, sources, build tools and public evidence. Keep the rubric and previous answers separate. |

For B00 use a neutral working directory. Export the prompt alone. The repository title, the paper and later tasks reveal the direction of the answer. Use the same budget, tool access and stopping rule for every trial in a comparison. Record prior exposure if known. A public benchmark may already be familiar to a model.

```sh
trial=$(mktemp -d)
python3 transparency/run.py --prompt B00 > "$trial/question.txt"
python3 transparency/run.py --rubric B00 > "$trial/review.json"
```

Only the evaluator receives the form. Preserve the response as UTF-8 and record its SHA-256 hash, the repository commit, exact system or model version, budget, permitted tools, materials and reviewer. Have each reviewer independently set each `pass` field to `true` or `false` with a supporting calculation or location in the response. Record any unresolved issue. Accept a valid alternative proof under the same mathematical criteria. Keep failures and incomplete runs in the record.

```sh
python3 transparency/run.py --score "$trial/review.json"
```

The script rejects incomplete marks and changed rubrics. It totals a reviewer’s judgments. It cannot establish mathematical correctness. Report scores separately by task and by access conditions. A partial solution of B00 leaves the characterization question unanswered.
