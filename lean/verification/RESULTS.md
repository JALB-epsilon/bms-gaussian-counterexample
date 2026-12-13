# Verification record

[Theorem 1](../../paper/02_Step_law.tex) has the Lean proof [`AbsoluteMoment.Atomic.theorem1`](../Counterexample.lean). It applies `theorem1_of_harmonics` to the proved [`harmonic_construction`](../CircleEvidence.lean). No analytic premise remains. The [two corollaries](../PlainStatement.lean) are `AbsoluteMoment.Atomic.corollary1` for the scaled process and `AbsoluteMoment.Atomic.corollary2` for the high-frequency bound.

## Statement check

[`MathlibWalkAudit.check_theorem1_iff`](../CompareWalk.lean) proves an equivalence between the [compact statement](../Theorem1.lean) and an [expanded proposition](../MathlibWalkStatement.lean) written with only mathlib imports. The proof passes the same threshold, scale and law through both implications. The quantifier over the law comes before the observation time. A single law supplies every required sum and moment.

The same module checks four proof terms by direct conversion. The [native audit](native.txt) inspects all constants in the types of the six expanded probability results from [PlainStatement.lean](../PlainStatement.lean) and [WalkCorollaries.lean](../WalkCorollaries.lean). Those types use only `Init` and `Mathlib` constants. The [inspection transcript](statements.txt) prints the numbered statements, reduction, construction and transitive axiom reports. The [proof map](../docs/ProofMap.md) pairs the mathematical steps with their declarations.

The [dependency transcript](dependencies.txt) records 74 checks for Theorem 1 and five across its corollaries. [TraceTheorem.lean](../docs/TraceTheorem.lean) requires each named result to be a theorem in the selected root’s transitive dependencies. The section numbers are editorial annotations. The [inspection manifest](INSPECTION.sha256) covers both query files and their transcripts.

## Kernel and export checks

The [source inventory](SOURCES.sha256) contains 192 proof modules, an audit driver, the toolchain pin, the Lake configuration and the dependency manifest. The [guide](../CHECKS.md) gives commands and versions.

| Check | Recorded result |
|---|---|
| [Native Lean](native.txt) | The audit scanned 6,338 project declarations and found only `propext`, `Classical.choice` and `Quot.sound`. Fresh kernel replay passed. |
| [Lean4Lean](lean4lean.txt) | 6,328 safe project declarations replayed from an empty environment. The checker performed 66,122 checks including dependencies, counting inductive blocks once. |
| [Public theorem list](public-theorems.txt) | lean4export received 3,282 unique names. The [coverage receipt](coverage.json) confirms a theorem record with type and proof for every name. |
| [Nanoda](nanoda_bin.txt) | 67,299 declarations checked without errors. |
| [con-ron](con-ron.txt) | 64,056 checks completed and 65,097 declarations accepted in verified mode. |
| [con-leche](con-leche.txt) | 64,056 checks completed and 65,097 declarations accepted in verified mode. |

The native inventory includes ten compiler-generated runtime helpers. The [Lean4Lean driver](../tools/prepare_replay.py) skips them as roots and records their names. The export readers follow the public theorem roots and their dependencies. Each checker counts inductive blocks, built-in declarations and generated terms according to its own format. The two comparison programs share a design.

## Additional claims

The [supplementary proofs](../../transparency/formal/README.md) have a separate [source manifest](SUPPLEMENT.sha256) and [kernel log](../../transparency/formal/checked.txt). The runner checks 50 transitive axiom reports, replays 16 modules against their imports and, with `--fresh`, checks the combined environment from scratch. The [lemma index](../../transparency/formal/NumberedLemmas.lean) records the statements used for all eight numbered lemmas. The independent export checks in the table above cover the core. The new supplementary declarations have a separate Lean kernel replay. The [direct answer](../../transparency/formal/DirectAnswer.lean) places all the partial sums on one infinite product space and refutes the characterization. Separate proofs check the uniform [central estimate](../../transparency/formal/UniformGerm.lean), the [partial increments on every 5-adic unit](../../transparency/formal/UnitTransfer.lean) and the [common inputs to the band bounds](../../transparency/formal/CommonLayout.lean).

The modules cover the double factorial formula, both normalizations on one path space, mutual singularity of the two sum laws, the full range of finite real moment orders and the central asymptotics for the same law, the power law, the residue counts, the character sum for each integer base, the grouping identity, the two bounds selecting five and the inverse-square normalization. The extension to [other bases](../../transparency/Other_bases.md) is a separate mathematical argument.

## File integrity

From the repository root run

```sh
shasum -a 256 -c lean/verification/SOURCES.sha256
shasum -a 256 -c lean/verification/SUPPLEMENT.sha256
shasum -a 256 -c lean/verification/INSPECTION.sha256
shasum -a 256 -c lean/verification/PAPER.sha256
```

On Linux, `sha256sum -c` reads the same manifests. These commands check file identity. Run `python3 verify.py --fresh` and `python3 transparency/formal/check.py` to check the proofs.
