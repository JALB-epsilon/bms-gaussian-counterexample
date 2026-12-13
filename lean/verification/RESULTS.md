# Verification record

The source inventory for these results is [SOURCES.sha256](SOURCES.sha256). It contains the Lean files directly inside the lean directory, pinned toolchain, Lake configuration and dependency manifest. The project has 192 audited modules and a separate audit driver. From the repository root, run `shasum -a 256 -c lean/verification/SOURCES.sha256` or `sha256sum -c lean/verification/SOURCES.sha256`.

| Check | Result on this inventory |
|---|---|
| [Lean build and fresh native replay](native.txt) | 6,333 project declarations scanned. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The full native replay passed. |
| [Lean4Lean](lean4lean.txt) | 6,323 project declarations replayed. 66,113 checks including dependencies, counting inductive blocks once. |
| [Public theorem roots](public-theorems.txt) | 3,278 unique theorem names were passed to lean4export. |
| [Nanoda](nanoda_bin.txt) | 67,290 declarations checked without errors. |
| [con-ron](con-ron.txt) | 64,047 checks completed in verified mode. |
| [con-leche](con-leche.txt) | 64,047 checks completed in verified mode. |

The [coverage receipt](coverage.json) records all 3,278 requested theorem names in proof-bearing theorem records before the three export readers ran. An independent parse found 5,514 project declarations in the export across all 192 modules. The public theorem roots determine this subset. The native audit examines the larger source inventory. Both the native replayer and Lean4Lean skip the ten partial runtime helpers when replaying terms.

The [external replay driver](../tools/prepare_replay.py) excluded 10 compiler-generated runtime helpers from its roots. They are named in [the Lean4Lean log](lean4lean.txt). The native inventory includes these helpers. The theorem export follows public roots and all of their dependencies. The [reproduction instructions](../CHECKS.md) explain the count conventions.

[Supplementary checks](../../transparency/formal/README.md) reassemble the power law, compare both normalizations on one probability space and verify the numerical bounds selecting base five. They run separately from the inventory above.

The [main proof](../Counterexample.lean) has no analytic hypotheses. The [harmonic construction](../CircleEvidence.lean) provides the existence theorem used in that proof. The public theorem inventory includes both declarations, the five expanded probability statements in [PlainStatement.lean](../PlainStatement.lean) and [WalkCorollaries.lean](../WalkCorollaries.lean), and the three [direct comparisons](../CompareWalk.lean) with statements elaborated using mathlib alone.

The type inspection found only `Init` and `Mathlib` constants in the five probability statements. Read the [statement and axiom transcript](statements.txt) and [proof map](../docs/ProofMap.md) to compare the formal claims with Theorem 1.
