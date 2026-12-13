# Proof map for the probability argument

[Section 2.1](../../paper/02_Step_law.tex) states Theorem 1 and proves Corollaries 1 and 2. Section 2.2 states the three estimates. Section 2.3 proves Theorem 1, including the formula for every mass in (2.9). The [introduction](../../paper/01_Introduction.tex) motivates the construction and [Appendix A](../../paper/11_Appendix_5_adic_integers.tex) derives the residue identities.

| Article | Closed Lean result | Content |
|---|---|---|
| Theorem 1 | [`theorem1`](../Counterexample.lean) | For every sufficiently large $j$, one scale and one probability law work for all $n$. |
| Corollary 1 | [`corollary1`](../PlainStatement.lean) | An infinite iid sequence with the $\sqrt n$ normalization. The law differs from every Gaussian, including point masses. |
| Corollary 2 | [`corollary2`](../PlainStatement.lean) | The modulus is strictly below one away from zero and has limsup one at infinity. |

[PlainStatement.lean](../PlainStatement.lean) gives the main result in standard probability notation. [Theorem1.lean](../Theorem1.lean) defines the shorter form used in the construction. The proof is [`AbsoluteMoment.Atomic.theorem1`](../Counterexample.lean). Its only step is the application of [`theorem1_of_harmonics`](../Reductions.lean) to [`harmonic_construction`](../CircleEvidence.lean).

```lean
theorem theorem1 : Theorem1 :=
  theorem1_of_harmonics harmonic_construction
```

[`MathlibWalkAudit.check_theorem1_iff`](../CompareWalk.lean) proves `AbsoluteMoment.Atomic.Theorem1 ↔ MathlibWalkAudit.Statement`. The [right side](../MathlibWalkStatement.lean) uses only mathlib imports. Both directions pass the same witnesses through the proof. In particular, the law is chosen after $j$ and before $n$. The upper moment cutoff uses an extended nonnegative integral, so the value $+\infty$ is unambiguous.

The [foundations guide](FoundationsGuide.md) explains the two normalizations and the infinite iid process. The [construction guide](Construction.md) gives the dependencies of the harmonic existence proof.

## Check the dependencies

From the root of a built checkout run

```sh
lake env lean lean/docs/TraceTheorem.lean
```

[TraceTheorem.lean](TraceTheorem.lean) uses Lean’s axiom collector on the checked kernel environment. It verifies that 74 named results occur in the transitive dependencies of `theorem1` and checks five further dependencies across the two corollaries. The [transcript](../verification/dependencies.txt) lists each result with its module. A theorem imported for comparison can be in the environment without being a dependency. For instance, the main proof uses `AtomicMellin.padicD_power_law`. The general equivalence `AtomicMellin.return_power_law_iff` is useful when reading the paper.

The section labels below describe the mathematics. The trace checks which named results occur in declaration types and proof terms. The equivalence theorem above checks the final proposition.

The trace includes the residue change in [Section 5](../../paper/05_Harmonic_equations.tex) (`child_inherits`, `child_leaves`), the $N^{13}$ bound in [equation (7.10)](../../paper/07_Fourier_estimates.tex) (`residual_product_scaled` followed by `off_cost`), and the separation of shifted copies in [Section 9](../../paper/09_Interval_weights.tex) (`sampling_split`). The [grid guide](GridGuide.md) explains how the signed residue classes work.

## The random walk

[ExactObservations.lean](../ExactObservations.lean) puts the product law of $n$ copies of a probability $\mu$ on functions `Fin n → ℝ`. The coordinate sum under this law is an iid partial sum. A single $\mu$ occurs outside the quantifier over $n$ in `Theorem1`.

| Field of `PaperLaw j σ μ` | Mathematical meaning |
|---|---|
| `concentrated` | The event $\sigma X\in\mathbb Z[1/5]$ has probability one. |
| `atoms` | Every element of that group has strictly positive mass under the law of $\sigma X$. |
| `asymmetric` | For every $c$, the image of $\mu$ under $x\mapsto 2c-x$ differs from $\mu$. |
| `readings` | The absolute first moment of the coordinate sum is $\sqrt{2n/\pi}$ for every $n>0$. |
| `moments` | For every $k\le4j+4$, $x^k$ is integrable and its integral agrees with that for $N(0,1)$. |
| `cutoff` | The nonnegative integral of the absolute power of order $4j+5$ equals $+\infty$. |
| `real_near_zero` | The imaginary part of the characteristic function vanishes on an open interval about zero. This is the local assertion in part (i). |

[Theorem 1(iii)](../../transparency/formal/GaussianMoments.lean) has an additional arithmetic check. The theorem `theorem1_explicit` uses the witnesses of `theorem1` and the recurrence for standard Gaussian moments to obtain the formula in the display, including $k=0$.

For the real orders in Section 2.3, [`Decay.real_moments`](../../transparency/formal/RealMoments.lean) uses the tail estimate. [`CentralWalk.theorem1_real_moments`](../../transparency/formal/CentralWalk.lean) fixes the same law and scale before quantifying over $0\le s<4j+5$.

The two moment fields use different integrals. A real-valued Lean integral by itself does not assert integrability. The field `moments` includes this assertion. The field `cutoff` uses the extended nonnegative reals, where infinity is an actual value.

To recover the original normalization, [`PaperLaw.original`](../Theorem1.lean) scales by $\sqrt{\pi/2}$. A Gaussian of positive variance assigns zero mass to the origin. A Gaussian of zero variance with an atom at the origin must be the point mass at zero. Its first observation is zero. The definition [`Counterexample`](../AtomicAssembly.lean) includes both cases.

## The three estimates in Section 2

[ThreeEstimates.lean](../ThreeEstimates.lean) fixes the constants in the proof. For example `order j` is $J=2j+1/2$, `alpha j` is $\alpha=4j+5$, `m j` is the decay exponent $\alpha+1$, and `smooth j` is $B=10j+16$. The theorem `smooth_large` checks the strict lower bound on $B$. The multiplier in the paper is unrelated to the Lean name `m j`.

| Paper | Lean statement | Proof and scope |
|---|---|---|
| Lemma 2.1 | `Construction.ReturnsLemma j` | [`returns_lemma`](../CircleEvidence.lean) supplies the return law for all sufficiently large $j$ through [SectionTen.lean](../SectionTen.lean) and [ReturnBridge.lean](../ReturnBridge.lean). |
| Lemma 2.2 | `Construction.CentralLemma j` | [`central_lemma`](../CentralConclusion.lean) proves it for $j\ge1$. See [the central guide](CentralGuide.md). |
| Lemma 2.3 | `Construction.SideLemma B` | [`side_lemma`](../SideLemma.lean) proves it for every natural $B$. See [the side guide](SideGuide.md). |

In `ReturnsLemma` the bound on the derivatives of every multiplier is chosen before the scale and residue. In `SideLemma` a constant and threshold are chosen before the allowed inputs $z_q$ and $r_n$. In particular the input sequences can depend on $\sigma$. The [three statements](../ThreeEstimates.lean) give the quantifier order explicitly. Each estimate then holds for all sufficiently large $\sigma$. This order allows `eventual_paperLaw` in [Assembly1.lean](../Assembly1.lean) to choose a common scale and apply the lemmas to each other's outputs.

## Exact cancellation

1. [AtomicAssembly.lean](../AtomicAssembly.lean) relates the absolute moment to the characteristic function. For $Y=\sigma X$ with characteristic function $\Psi$, the difference from the Gaussian mean absolute sum is $-I_n(\Psi)/\pi$. For $S_n=\sum_i X_i$ the difference is $-I_n(\Psi)/(\pi\sigma)$, as in Section 2.3.
2. [IntervalSplit.lean](../IntervalSplit.lean), [ExplicitRows.lean](../ExplicitRows.lean), [RescaleRows.lean](../RescaleRows.lean) and [RescaleIntervals.lean](../RescaleIntervals.lean) partition the integral, track the integer translates and rescale the variables. [MainIntegral.lean](../MainIntegral.lean) combines the central term with the returned mass.
3. [Assembly1.lean](../Assembly1.lean) defines the residual sequence $r_n=-\sigma I_n(\Psi_0)/2$. The central and return estimates imply the size bound required by the side lemma. The added intervals are disjoint from each other and the original profile. They contribute exactly $2r_n/\sigma$.
4. One side function corrects the entire residual sequence. One Fourier profile and one step law therefore work for every $n$.

## Positive masses and moments

The inverse transform is first computed on each residue class. [ScalarEstimates.lean](../ScalarEstimates.lean) and [ProfileDecay.lean](../ProfileDecay.lean) combine the lower bound on the central transform and the two error estimates. The error is compared to the leading term after factoring out the probability of the residue. This comparison is uniform even for residues of very small mass.

[PhysicalBounds.lean](../PhysicalBounds.lean) transfers the pointwise bounds to positive atoms and summability. In the tails the power is $|x|^{-(4j+6)}$. Multiplication by $|x|^{4j+4}$ leaves a summable square tail, whereas multiplication by $|x|^{4j+5}$ leaves harmonic divergence on a single residue class. [MomentGerm.lean](../MomentGerm.lean) uses the local expansion of the characteristic function with the already established integrability to identify the finite moments.

[PaperConstruction.lean](../PaperConstruction.lean) supplies all fields of `PaperLaw` from the profiles. [Assembly1.lean](../Assembly1.lean) chooses a common threshold for $j$. [Reductions.lean](../Reductions.lean) supplies the central and side lemmas and proves the corollary for any prescribed finite moment order.

## The harmonic systems

| Section | Argument | Proof |
|---|---|---|
| 4 | Compound Poisson jumps and relative errors | [Mellin guide](MellinGuide.md), [harmonic data](HarmonicData.md) |
| 5 | Nested signed grids with controlled additive relations | [Grid guide](GridGuide.md) |
| 6 | Positive layers and bounds for other representatives | [DensityRealization](../DensityRealization.lean), [OtherBounds](../OtherBounds.lean) |
| 7 | Summable bounds for the selected classes and exterior | [EnvelopeDominant](../EnvelopeDominant.lean), [SevenSites](../SevenSites.lean), [ExteriorEstimate](../ExteriorEstimate.lean) |
| 8 | Integer equation on the compact trial set | [Integer guide](IntegerGuide.md), [CircleAssembly](../CircleAssembly.lean) |
| 9 | Real-frequency correction at the integer solution | [Continuum guide](ContinuumGuide.md), [NineConcrete](../NineConcrete.lean) |
| 10 | Conductor bounds, summability and the return law | [CylinderFourier](../CylinderFourier.lean), [SectionTen](../SectionTen.lean) |

The theorem `band_inputs` in [CircleEvidence](../CircleEvidence.lean) supplies the estimates on the same trial set. [`BandInput.harmonics`](../BandConstruction.lean) solves the integer equations and then applies the real-frequency estimates at the resulting fixed point. The law on the units is unchanged. This gives the existence theorem used at the top of this page.

## Original question

The [direct statement](../../transparency/formal/DirectAnswer.lean) starts from the proved scaled law in [WalkCorollaries.lean](../WalkCorollaries.lean). It constructs the infinite product, obtains independence and the common marginal on its coordinates, and applies the finite-selection theorem to each prefix. The existential witnesses precede the quantifier over the sample size. The separate negation of the implication follows from [the mathlib comparison](../CompareWalk.lean).

## Details to compare in the two proofs

The [numbered index](../../transparency/formal/README.md#the-eight-numbered-lemmas) gives a declaration for each part of all eight lemmas. The [Lean file](../../transparency/formal/NumberedLemmas.lean) displays their types in paper order. The comparison below includes proof choices where different estimates yield the same conclusion.

| Paper | What to inspect in Lean |
|---|---|
| Section 2.3, cancellation | [`estimate_residual`](../Assembly1.lean) carries both bounds, $C\sigma^{1-25n}$ from the central interval and $CW\sigma^{-1-125n}$ from the returns. [`cancel`](../AtomicAssembly.lean) uses the factor two for the reflected interval. |
| Section 2.3, equation (2.9) | [RescaleRows](../RescaleRows.lean) proves `centralBracket_scale`, `residueBracket_scale` and `sideBracket_scale`. [`Decay.bracket`](../PhysicalBounds.lean) controls the bracket after division by the residue mass. |
| Lemma 2.2 | [UniformGerm.lean](../../transparency/formal/UniformGerm.lean) keeps one constant for the local Gaussian remainder on the unit interval, for all sufficiently large scales and the same central profile. |
| Section 3.1 | [`Layers.cancellation`](../CentralLaplace.lean) takes the level threshold $56\log\sigma$ where the paper takes $0.9\,T_\sigma=57.6\log\sigma$. Both errors fit the bound $\sigma^{-25n}$. In the tail estimate [`cutoffError_controlled`](../CentralGaussian.lean) uses the sufficient bound $e^{-T_\sigma/8}=o(\kappa)$. |
| Section 4 and Lemma 4.1 | [`band_inputs`](../CircleEvidence.lean) specializes to $J=2j+1/2$ for the main theorem. The supplementary [`BridgeAudit.independent_power`](../../transparency/formal/FinalPower.lean) gives the power law for every sufficiently large real $J$. |
| Section 5 | [`fourier_logProfile_mellin`](../Mellin.lean) computes the modes. `coefficient_pos` proves positivity of the coefficient at zero. |
| Section 6 and Lemma 6.1 | [`layer_partial`](../RieszResponse.lean) retains the factor $1-c$ in (6.4). The same module proves `average_bounds` and `layer_core`. [`early_localized`](../DensityLayer.lean) rescales the increment. [UnitTransfer.lean](../../transparency/formal/UnitTransfer.lean) identifies the integral at any 5-adic unit with its value at the integer representative modulo $5^{D_\ell}$. The theorem `UnitTransfer.lemma6_1` covers the full class, including the core. [`restored_increment`](../CyclicRestore.lean) handles the later grids. [`Realization.at_site`](../SiteRealization.lean) gives the prescribed value at each site after all layers have been added. |
| Section 7 | [`exceptional_peak`](../EnvelopeAbsorption.lean) bounds the exceptional term by $\sqrt{A_\ell}$. The summation uses a [telescoping upper bound](../EnvelopeBudget.lean) for the level weights. |
| Lemma 8.1 | [`level_bound` and `level_sum`](../CircleLevel.lean) feed [`total_band_bound`](../CircleTotal.lean). [`IntegerError.lemma8_1`](../../transparency/formal/IntegerError.lean) retains the rate $C(N^{-100}+N^{10}R^2)$ and conjugate symmetry before the main proof bounds the error by $3R/4$. |
| Lemma 9.1 | [`Layout.linear_bound`](../NineLinear.lean) gives the error from the identity on each weighted frequency band. |
| Lemma 9.2 | [`Layout.origin_bound`](../NineConclusion.lean) and [`Layout.higher_bound`](../NineHigher.lean) control the value at zero and the nonlinear difference. [`eventually_concrete`](../NineConcrete.lean) supplies the estimates for the construction. [`System.Estimates.outputs`](../NineCorrection.lean) applies the fixed point argument to the smaller disk. [CommonLayout.lean](../../transparency/formal/CommonLayout.lean) obtains Lemmas 8.1, 9.1 and 9.2 with the same unit law, envelope and sampling map. |
| Section 10 | [`resolved_bound` and `resolved_fourier`](../CylinderFourier.lean) construct the coefficients on the countable residue group and verify the transforms at integer frequencies. [`SamplesOn.raw`](../SectionTen.lean) supplies these data to the return estimate. The paper uses a function $B_z$ on all of $\mathbb Z_5$ to describe the extension. |

The main theorem requires integer moments through $4j+4$ and divergence at $4j+5$. The printed tail bound also gives finiteness at every real order $0\le s<4j+5$. The main Lean theorem records the integer assertions.

## Independent statement checks

The module [MathlibWalkStatement](../MathlibWalkStatement.lean) imports only mathlib. The proofs in [CompareWalk](../CompareWalk.lean) inhabit its targets by direct conversion. [KernelAudit](../KernelAudit.lean) also checks the source modules of the constants in the six expanded probability statements. These include the two [walk corollaries](../WalkCorollaries.lean).

[ReadTheorem.lean](ReadTheorem.lean) prints the statements, proof terms for the main implications, and transitive axiom reports. Compare the [recorded output](../verification/statements.txt) with the [reproduction instructions](../CHECKS.md).

## Arithmetic in the introduction and Appendix A

| Claim | Supplementary theorem |
|---|---|
| The two experiments give mutually singular sum laws at every time, with the same first absolute moment | [`theorem1_sum_laws`](../../transparency/formal/SumLaws.lean) |
| The characteristic function has a negative leading correction near zero for the same law as Theorem 1 | [`CentralWalk.walk_asymptotics`](../../transparency/formal/CentralWalk.lean) |
| The central loss has order $n^{-J-1/2}$ at a fixed scale, with the sign and coefficient in Section 3 | [`CentralLimit.central_asymptotics`](../../transparency/formal/CentralLimit.lean) |
| A pair of nonzero digits covers every target from base three onward. The parent and its two children also need at least three digits | [`BaseChoice.two_jump_digits`, `two_jump_coverage` and `three_continuations`](../../transparency/formal/BaseFive.lean) |
| Powers of an integer base clear the corresponding denominators. Grouping digits leaves the real fractions unchanged | [`BaseChoice.phase_alignment` and `grouped_fractions`](../../transparency/formal/BaseFive.lean) |
| A mismatch at the last digit contributes $-1/(b-1)$. Its absolute value is strictly less than one exactly when $b\ge3$ | [`BaseChoice.digit_sum`, `last_digit` and `mismatch_contracts`](../../transparency/formal/BaseFive.lean) |
| Omitting multiples of $b$ from the signed inverse-square sum gives $2(1-b^{-2})\zeta(2)$, including for a composite block base | [`ZetaWeight.signed_weight`](../../transparency/formal/ZetaWeight.lean) |
| The two numerical inequalities in Appendix A hold together precisely at base five | [`BaseChoice.base_five_iff`](../../transparency/formal/BaseFive.lean) |

The [supplementary driver](../../transparency/formal/check.py) builds and replays these results against the pinned project.

## The weight of the first grid

[Section 5](../../paper/05_Harmonic_equations.tex) starts with the signed inverse-square sum over integers prime to five. [SiteWeights.lean](../SiteWeights.lean) defines `SectionFive.Scale.Wstar`. [SiteRatios.lean](../SiteRatios.lean) chooses the grid so that `S.W 0 = Wstar / 2`. The [supplementary evaluation](../../transparency/formal/ZetaWeight.lean) proves `Wstar_eq_zeta_two`, `Wstar_eq_pi_sq` and `W_zero_eq_pi_sq`. These give $W_*=8\pi^2/25$ and $W_0=4\pi^2/25$. In [Section 3.2](../../paper/03_Central_and_side_intervals.tex), [SideWeights.lean](../SideWeights.lean) uses the same Basel identity to bound the side terms by $4/27$.
