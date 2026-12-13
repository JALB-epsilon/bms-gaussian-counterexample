# Two additional checks in Lean

Run `python3 transparency/formal/check.py` at the repository root after [building the project](../../lean/CHECKS.md). The runner uses the pinned toolchain, writes temporary object files, checks the axiom reports and calls `leanchecker` against the built dependencies. The [recorded log](checked.txt) comes from a checkout with the pinned dependency cache.

## A probability statement independent of the project notation

[FinalTarget.lean](FinalTarget.lean) imports mathlib alone. It asks for a probability measure on real sequences and one common marginal law. It spells out independence by intersections of Borel events. It requires both sum identities on the same path space, with the real square root and explicit integrability. It states positivity at every scaled base-five rational, excludes every real Gaussian, matches moments through $4j+4$ and takes an extended nonnegative integral at $4j+5$.

[CheckFinal.lean](CheckFinal.lean) proves `pathSpaceTransfer` from the finite-product formulation. The application `semanticCrosscheck` uses the proof of [the mathlib comparison](../../lean/CompareWalk.lean). This checks the translation from finite integrals to a process. It reuses the established existence theorem.

## A direct check of the return estimate

[FinalPower.lean](FinalPower.lean) imports [CircleAssembly](../../lean/CircleAssembly.lean) and [NineConcrete](../../lean/NineConcrete.lean). It constructs the positive unit law and proves `BridgeAudit.independent_power` without importing the final wrapper [CircleEvidence](../../lean/CircleEvidence.lean). A single radius works for all times and all rates. The conclusion includes the lower bound for the real parts, absolute convergence, and the coefficient conditions in `BetaBridge.Raw`. The theorem `BridgeAudit.multiplier_even` extracts evenness of the relative multipliers.

These extra files are separate from the 192 source modules in the main audit. Their native replay uses the previously built imports. The other four readers were run on the main construction, as described in the [verification record](../../lean/verification/RESULTS.md).
