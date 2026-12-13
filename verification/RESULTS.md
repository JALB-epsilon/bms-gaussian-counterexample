# Verification record

The source inventory for these results is [SOURCES.sha256](SOURCES.sha256). It contains the top-level Lean files, pinned toolchain, Lake configuration and dependency manifest. The project has 99 audited modules and a separate audit driver. From the repository root, run `shasum -a 256 -c verification/SOURCES.sha256` or `sha256sum -c verification/SOURCES.sha256`.

| Check | Result on this inventory |
|---|---|
| [Lean build and fresh native replay](native.txt) | 4,356 project declarations scanned. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The full native replay passed. |
| [Lean4Lean](lean4lean.txt) | 4,349 project declarations replayed. 62,838 checks including dependencies, counting inductive blocks once. |
| [Public theorem roots](public-theorems.txt) | 2,212 unique theorem names were passed to lean4export. |
| [Nanoda](nanoda_bin.txt) | 64,256 declarations checked without errors. |
| [con-ron](con-ron.txt) | 61,064 checks completed in verified mode. |
| [con-leche](con-leche.txt) | 61,064 checks completed in verified mode. |

The [external replay driver](../tools/prepare_replay.py) excluded 7 compiler-generated runtime helpers from its roots. They are named in [the Lean4Lean log](lean4lean.txt). The native inventory includes these helpers. The theorem export follows public roots and all of their dependencies. The [reproduction instructions](../CHECKS.md) explain the count conventions.

These results check the implications in [Reductions.lean](../Reductions.lean) and [BandConstruction.lean](../BandConstruction.lean). Their hypotheses remain explicit. In particular no replay establishes the existence of the required harmonic data.
