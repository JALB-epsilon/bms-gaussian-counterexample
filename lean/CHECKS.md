# Reproducing the Lean checks

## Mathematical scope

The declaration [`AbsoluteMoment.Atomic.theorem1`](Counterexample.lean) proves [the paper’s theorem](Theorem1.lean). The witness theorem [`harmonic_construction`](CircleEvidence.lean) supplies the premise of the earlier reduction. [PlainStatement.lean](PlainStatement.lean) and [WalkCorollaries.lean](WalkCorollaries.lean) state the consequences in finite and infinite product notation. The [proof map](docs/ProofMap.md) identifies the intermediate estimates.

## Native build

The toolchain is [Lean 4.29.0-rc3](https://github.com/leanprover/lean4/releases/tag/v4.29.0-rc3) at `5d86aa4032284a5242470e95fbe25f1ff506763d`. [lake-manifest.json](../lake-manifest.json) pins mathlib at [e8ea1af](https://github.com/leanprover-community/mathlib4/commit/e8ea1afc32790ce1d4e1a4e45cc412ba9388716b) and fixes the transitive dependencies. Run these commands from a checkout with [elan](https://github.com/leanprover/elan), Git and Python 3 installed.

```sh
python3 verify.py --cache --fresh
lake env lean lean/docs/ReadTheorem.lean
lake env lean lean/docs/TraceTheorem.lean
```

On an existing checkout with the cache in place, omit `--cache`. A first run requires internet access and several gigabytes of disk space for the Lean dependencies and build artifacts. The repository omits compiled Lean artifacts and dependency caches. The initial reproduction test used a locally populated dependency cache with these pins.

1. [verify.py](../verify.py) checks that every source module in `lean/` is in the inventory of [KernelAudit.lean](KernelAudit.lean). The audit file is the importing entry point. [ReadTheorem.lean](docs/ReadTheorem.lean) contains only queries.
2. `lake build KernelAudit` elaborates the sources. The audit scans all recorded constants from the listed modules, including private declarations. It rejects direct project axioms and checks transitive axioms against `propext`, `Classical.choice` and `Quot.sound`. An admitted proof would introduce `sorryAx` and fail. The audit also traverses every constant in the types of the six principal probability results. Each must come from `Init` or `Mathlib`. A [separate module](MathlibWalkStatement.lean) elaborates the four headline targets with only mathlib imports. [CompareWalk.lean](CompareWalk.lean) checks the public proof terms against them by direct conversion. It also proves `MathlibWalkAudit.check_theorem1_iff` by passing the witnesses through both implications.
3. `lake env leanchecker -v --fresh KernelAudit` replays the environment, including the imported dependencies, in a fresh native kernel. Without `--fresh` the script instead checks small batches of modules against their imports.
4. The [inspection script](docs/ReadTheorem.lean) prints the statement, the inputs and the axiom reports together. Compare your output with the [recorded transcript](verification/statements.txt). In particular, `#check theorem1`, `#check corollary1` and `#check corollary2` give the numbered results, `#print theorem1` shows the unconditional proof and `#print harmonic_construction` shows how its analytic input is obtained.
5. [TraceTheorem.lean](docs/TraceTheorem.lean) checks the transitive dependencies of each numbered result in the kernel environment. It requires 74 selected theorem names for Theorem 1, two for Corollary 1 and three for Corollary 2. These are selected landmarks in the proof. Lean follows the declarations in types and terms. The [section assignments](docs/ProofMap.md) are a mathematical comparison with the article. The [expected output](verification/dependencies.txt) lists each name with its source module.

## Lean4Lean replay

The [Lean4Lean checker](https://github.com/digama0/lean4lean/tree/9e068dc21e6bebb8642e00c91305d03794355c46) was built against the same release candidate. Its unmodified `Lean4Lean.addDecl` checks a dependency closure in an initially empty environment. The upstream whole-environment driver encountered problems on unrelated imports in this setup. [prepare_replay.py](tools/prepare_replay.py) creates a separate command-line driver from the pinned upstream file. It selects all safe project declarations and recursively visits their dependencies. It also pins the toolchain and Batteries in a **disposable clone**. It leaves the kernel implementation unchanged.

```sh
work=$(mktemp -d)
git clone https://github.com/digama0/lean4lean.git "$work/lean4lean"
git -C "$work/lean4lean" checkout --detach 9e068dc21e6bebb8642e00c91305d03794355c46
python3 lean/tools/prepare_replay.py "$work/lean4lean"
(cd "$work/lean4lean" && lake build project_replay)
python3 verify.py --fresh --lean4lean "$work/lean4lean/.lake/build/bin/project_replay"
```

The native and Lean4Lean replayers both skip partial or unsafe runtime declarations. The native axiom inventory counts all of them. The driver reports compiler-generated `._unsafe_rec` runtime helpers separately. It fails on any other unsafe or partial project declaration. The generated driver is a program for running the checker and is never imported by the proof.

## Public-theorem export

[tools/external.py](tools/external.py) runs the [name enumeration](tools/Roots.lean.in) on the compiled environment. It enumerates constants of kind `thmInfo` in the audited modules, excluding internal and private names. The exporter keeps dependencies of those roots, including private lemmas they use. The check uses [lean4export](https://github.com/leanprover/lean4export/tree/cb4cd708e90f35252735c662bc97b55980d780a4) at the specified commit. The reader programs used in the recorded run came from the official [Lean 4.36.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.36.0). That distribution supplies the readers only. The project and exporter use the pinned older Lean.

```sh
elan toolchain install leanprover/lean4:v4.36.0
bin_dir="$(elan run leanprover/lean4:v4.36.0 lean --print-prefix)/bin"
work=$(mktemp -d)
git clone https://github.com/leanprover/lean4export.git "$work/export"
git -C "$work/export" checkout --detach cb4cd708e90f35252735c662bc97b55980d780a4
(cd "$work/export" && lake build lean4export)
python3 lean/tools/external.py --exporter "$work/export/.lake/build/bin/lean4export" \
  --bin-dir "$bin_dir" --out "$work/checked"
```

Use a distribution containing `nanoda_bin`, `con-ron` and `con-leche`. One may also pass the absolute path of an unpacked distribution's `bin` directory. The script writes theorem names, NDJSON, a Nanoda configuration and separate logs to the new output directory. The NDJSON is large. Do not add it to Git.

Nanoda runs with a three-axiom allowlist. The two comparator implementations run with `--verified`. Counts differ because the tools handle inductive blocks, prelude records and declarations differently. The comparator programs share a design. Outputs from different readers do not constitute separate mathematical reviews. See [Lean's external kernel documentation](https://lean-lang.org/doc/reference/latest/External-Kernels/).

## Public theorem coverage

Before export, the driver requires the unconditional theorem, its harmonic input, all three reductions, the six probability results, the limsup theorem, the four direct comparisons with mathlib statements and the two-way equivalence. After export it checks the Lean commit and format, decodes the name table and requires exactly one theorem record with type and proof indices for every requested name. The readers check the terms in those records. A successful coverage scan writes `coverage.json` in the output directory with both root counts, the export metadata and the SHA-256 digest of the NDJSON file.

Run `python3 lean/tools/test_external.py` from the project root for the Python coverage tests. They use synthetic records and require no Lean installation. The full reader checks use the command above.

## Supplementary checks

Run `python3 transparency/formal/check.py` after the native build to check the explicit moment values, a separate path-space statement, mutual singularity of the two sum laws, the central asymptotics, the power law with a common radius, the numerical criterion selecting base five and the exact values of both inverse-square weights in Section 5. The [supplementary guide](../transparency/formal/README.md) specifies the declarations and the boundary of each test. The [benchmark](../transparency/README.md) also contains deterministic exercises that run without Lean.

The [direct formulation](../transparency/formal/DirectAnswer.lean) excludes all Gaussian laws in the square-root normalization, including point masses. The [common-estimate proof](../transparency/formal/CommonLayout.lean) checks the parameters of the integer and continuous equations together.

For a clean replay of the entire dependency graph, including the [eight numbered lemmas](../transparency/formal/NumberedLemmas.lean), run `python3 transparency/formal/check.py --fresh`. It checks 50 transitive axiom reports and loads the core audit and all supplementary modules into a single replay root. The command `python3 transparency/run.py` checks file hashes, the paper links, and the order and labels of the numbered results against the release records.

## Recorded result

See [verification results](verification/RESULTS.md) for the tested snapshot, the number of roots, the helper exclusions, and the build and replay summaries.
