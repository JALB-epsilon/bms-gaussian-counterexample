# Supplementary Lean checks

Run `python3 transparency/formal/check.py` at the repository root after [building the project](../../lean/CHECKS.md). The runner uses the pinned toolchain, writes temporary object files, checks the axiom reports and calls `leanchecker` against the built dependencies. The [recorded log](checked.txt) comes from a checkout with the pinned dependency cache.

## A probability statement independent of the project notation

[FinalTarget.lean](FinalTarget.lean) imports mathlib alone. It asks for a probability measure on real sequences and one common marginal law. It spells out independence by intersections of Borel events. It requires both sum identities on the same path space, with the real square root and explicit integrability. It states positivity at every scaled base-five rational, excludes every real Gaussian, matches moments through $4j+4$ and takes an extended nonnegative integral at $4j+5$.

[CheckFinal.lean](CheckFinal.lean) proves `pathSpaceTransfer` from the finite-product formulation. The application `semanticCrosscheck` uses the proof of [the mathlib comparison](../../lean/CompareWalk.lean). This checks the translation from finite integrals to a process. It reuses the established existence theorem.

## A direct check of the return estimate

[FinalPower.lean](FinalPower.lean) imports [CircleAssembly](../../lean/CircleAssembly.lean) and [NineConcrete](../../lean/NineConcrete.lean). It constructs the positive unit law and proves `BridgeAudit.independent_power` without importing the final wrapper [CircleEvidence](../../lean/CircleEvidence.lean). A single radius works for all times and all rates. The conclusion includes the lower bound for the real parts, absolute convergence, and the coefficient conditions in `BetaBridge.Raw`. The theorem `BridgeAudit.multiplier_even` extracts evenness of the relative multipliers.

## Numerical choice of the prime

[BaseFive.lean](BaseFive.lean) uses mathlib alone. For an integer $b\ge 2$, `BaseChoice.base_five_iff` proves

$$
\left( \frac{1}{b-1}\le\frac14 \quad\text{and}\quad
\frac{1-\cos(2\pi/b)}{2}>\frac14 \right)
\quad\Longleftrightarrow\quad b=5 .
$$

The bounds come from the [residue calculation in Appendix A](../../paper/11_Appendix_5_adic_integers.tex) and the [rate estimate in Section 9](../../paper/09_Interval_weights.tex). `UnitHaar.char_mean` and `UnitHaar.increment_character` in [UnitHaar.lean](../../lean/UnitHaar.lean) implement the finite averages at base five. `ContinuousMellin.adjustedRate_lower` in [ContinuousMellin.lean](../../lean/ContinuousMellin.lean) retains half of the initial lower bound on the real part of the rate. The new equivalence checks the choice of constants. It leaves the question of different constants for other primes untouched.

These extra files are separate from the 192 source modules in the main audit. Their native replay uses the previously built imports. The other four readers were run on the main construction, as described in the [verification record](../../lean/verification/RESULTS.md).
