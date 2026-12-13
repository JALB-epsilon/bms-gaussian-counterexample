# Supplementary Lean checks

Run `python3 transparency/formal/check.py` at the repository root after [building the project](../../lean/CHECKS.md). The runner uses the pinned toolchain, writes temporary object files, checks the axiom reports and calls `leanchecker` against the built dependencies. The [recorded log](checked.txt) comes from a checkout with the pinned dependency cache.

## A probability statement independent of the project notation

[FinalTarget.lean](FinalTarget.lean) imports mathlib alone. It asks for a probability measure on real sequences and one common marginal law. It spells out independence by intersections of Borel events. It requires both sum identities on the same path space, with the real square root and explicit integrability. It states positivity at every scaled base-five rational, excludes every real Gaussian, matches moments through $4j+4$ and takes an extended nonnegative integral at $4j+5$.

[CheckFinal.lean](CheckFinal.lean) proves `pathSpaceTransfer` from the finite-product formulation. The application `semanticCrosscheck` uses the proof of [the mathlib comparison](../../lean/CompareWalk.lean). This checks the translation from finite integrals to a process. It reuses the established existence theorem.

## The moment formula in Theorem 1

[GaussianMoments.lean](GaussianMoments.lean) differentiates the identity $M'(t)=tM(t)$ for the moment generating function of the standard Gaussian. At zero the recurrence is $m_{k+2}=(k+1)m_k$, with $m_0=1$ and $m_1=0$. Thus odd moments vanish and even moments equal $(k-1)!!$. At $k=0$, Lean's natural subtraction gives $0-1=0$, and $0!!=1$ agrees with the convention $(-1)!!=1$.

`PaperLaw.explicit_moments` gives these values for each witness, including integrability. `theorem1_explicit` supplies those witnesses for every sufficiently large $j$ from the unconditional theorem. The field `cutoff` records divergence at $4j+5$.

## The two experiments in the introduction

[SumLaws.lean](SumLaws.lean) takes the distribution of the sum under the finite product used in Theorem 1. The single theorem `AbsoluteMoment.Atomic.theorem1_sum_laws` uses the same step law for all positive integers $n$. It proves

$
\mathbb P(S_n=0)\ge\mathbb P(X=0)^n>0,\qquad
\mathcal L(S_n)\perp N(0,n),\qquad
\mathbb E|S_n|=\sqrt{2n/\pi}.
$

The event that all coordinates vanish gives the lower bound. The countable group has probability one under the sum law and zero under the Gaussian.

## A direct check of the return estimate

[FinalPower.lean](FinalPower.lean) imports [CircleAssembly](../../lean/CircleAssembly.lean) and [NineConcrete](../../lean/NineConcrete.lean). It constructs the positive unit law and proves `BridgeAudit.independent_power` without importing the final wrapper [CircleEvidence](../../lean/CircleEvidence.lean). A single radius works for all times and all rates. The conclusion includes the lower bound for the real parts, absolute convergence, and the coefficient conditions in `BetaBridge.Raw`. The theorem `BridgeAudit.multiplier_even` extracts evenness of the relative multipliers.

## Size and sign of the central loss

[CentralLimit.lean](CentralLimit.lean) uses the analytic branch and profile of [Lemma 2.2](../../lean/CentralConclusion.lean). For every $j\ge1$ the theorem `CentralLimit.central_asymptotics` obtains the same central estimates together with the leading term at zero, the Gaussian integral limit and the size of the first term in equation (2.2). With $\sigma$ fixed, these limits are

$
\sqrt n\int_{\mathbb R}\Phi(w)^n\,dw \longrightarrow\sqrt{2\pi},
\qquad
n^{J+1/2}\int_{\mathbb R}
\frac{F(v)^n-e^{-n\sigma^2v^2/2}}{v^2}\,dv
\longrightarrow -D_\sigma\frac{\sqrt{2\pi}}{\sigma}.
$

The proof uses the same profile $F(v)=\Phi(\sigma v)$ in both formulas. This justifies the order of the loss discussed in the introduction. Exact equality for each $n$ uses the full estimates and the side correction in the main proof.

[CentralWalk.lean](CentralWalk.lean) keeps the chosen profile through the construction of the probability law. In `CentralWalk.walk_asymptotics` the very same witnesses satisfy `PaperLaw`, the local expansion of the characteristic function and the two integral limits above. This extra claim is proved by retaining the witnesses during assembly.

## Numerical choice of the prime

[BaseFive.lean](BaseFive.lean) uses mathlib alone. For an integer $b\ge 2$, `BaseChoice.base_five_iff` proves

$$
\left( \frac{1}{b-1}\le\frac14 \quad\text{and}\quad
\frac{1-\cos(2\pi/b)}{2}>\frac14 \right)
\quad\Longleftrightarrow\quad b=5 .
$$

The bounds come from the [residue calculation in Appendix A](../../paper/11_Appendix_5_adic_integers.tex) and the [rate estimate in Section 9](../../paper/09_Interval_weights.tex). `UnitHaar.char_mean` and `UnitHaar.increment_character` in [UnitHaar.lean](../../lean/UnitHaar.lean) implement the finite averages at base five. `ContinuousMellin.adjustedRate_lower` in [ContinuousMellin.lean](../../lean/ContinuousMellin.lean) retains half of the initial lower bound on the real part of the rate. The new equivalence checks the choice of constants. It leaves the question of different constants for other primes untouched.

These extra files are separate from the 192 source modules in the main audit. Their native replay uses the previously built imports. The other four readers were run on the main construction, as described in the [verification record](../../lean/verification/RESULTS.md).

## Inverse-square weights

[ZetaWeight.lean](ZetaWeight.lean) uses the actual `SectionFive.Scale.Wstar` in [SiteWeights.lean](../../lean/SiteWeights.lean). The signed sum omits the multiples of five. Pairing opposite signs and reindexing the omitted terms gives

$$
W_*=2(1-5^{-2})\sum_{n\ge1}n^{-2}=\frac{8\pi^2}{25},
\qquad W_0=\frac{W_*}{2}=\frac{4\pi^2}{25}.
$$

The declarations `Wstar_eq_zeta_two`, `Wstar_eq_pi_sq` and `W_zero_eq_pi_sq` are in the namespace `ZetaWeight`. The first identifies the series. The second invokes mathlib's `hasSum_zeta_two`. The third evaluates the first grid weight for every project scale. These calculations explain the normalization in [Section 5](../../paper/05_Harmonic_equations.tex). The main proof uses bounds on the positive sum and its ratio to the first grid weight.
