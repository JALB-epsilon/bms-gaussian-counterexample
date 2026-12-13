# Proof map for the probability argument

The [introduction](../../paper/01_Introduction.tex) motivates the construction. [Section 2.1](../../paper/02_Step_law.tex) states Theorem 1 and Corollary 1. Their Lean names are [`theorem1`](../Counterexample.lean) and [`corollary1`](../PlainStatement.lean). The [proof in Section 2.2](../../paper/02_Step_law.tex) is the place to compare cancellation and inversion. [Appendix A](../../paper/11_Appendix_5_adic_integers.tex) derives the finite residue formulas used in the construction.

[PlainStatement.lean](../PlainStatement.lean) gives the main result in standard probability notation. [Theorem1.lean](../Theorem1.lean) defines the shorter form used in the construction. The proof is [`AbsoluteMoment.Atomic.theorem1`](../Counterexample.lean). Its only step is the application of [`theorem1_of_harmonics`](../Reductions.lean) to [`harmonic_construction`](../CircleEvidence.lean).

```lean
theorem theorem1 : Theorem1 :=
  theorem1_of_harmonics harmonic_construction
```

[`MathlibWalkAudit.check_theorem1_iff`](../CompareWalk.lean) proves `AbsoluteMoment.Atomic.Theorem1 ↔ MathlibWalkAudit.Statement`. The [right side](../MathlibWalkStatement.lean) uses only mathlib imports. Both directions pass the same witnesses through the proof. In particular, the law is chosen after $j$ and before $n$. The upper moment cutoff uses an extended nonnegative integral, so the value $+\infty$ is unambiguous.

The [foundations guide](FoundationsGuide.md) explains the two normalizations and the infinite iid process. The [construction guide](Construction.md) gives the dependencies of the harmonic existence proof.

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
| `real_near_zero` | The imaginary part of the characteristic function vanishes on an open interval about zero. This field records the additional assertion in the introduction. |

The two moment fields use different integrals. A real-valued Lean integral by itself does not assert integrability. The field `moments` includes this assertion. The field `cutoff` uses the extended nonnegative reals, where infinity is an actual value.

To recover the original normalization, [`PaperLaw.original`](../Theorem1.lean) scales by $\sqrt{\pi/2}$. A Gaussian of positive variance assigns zero mass to the origin. A Gaussian of zero variance with an atom at the origin must be the point mass at zero. Its first observation is zero. The definition [`Counterexample`](../AtomicAssembly.lean) includes both cases.

## The three estimates in Section 2

[ThreeEstimates.lean](../ThreeEstimates.lean) fixes the constants in the proof. For example `order j` is $J=2j+1/2$, `alpha j` is $\alpha=4j+5$, `m j` is the decay exponent $\alpha+1$, and `smooth j` is $B=10j+16$. The theorem `smooth_large` checks the strict lower bound on $B$. The multiplier in the paper is unrelated to the Lean name `m j`.

| Paper | Lean statement | Proof and scope |
|---|---|---|
| Lemma 2.1 | `Construction.ReturnsLemma j` | [`returns_lemma`](../CircleEvidence.lean) supplies the return law for all sufficiently large $j$ through [SectionTen.lean](../SectionTen.lean) and [ReturnBridge.lean](../ReturnBridge.lean). |
| Lemma 2.2 | `Construction.CentralLemma j` | [`central_lemma`](../CentralConclusion.lean) proves it for $j\ge1$. See [the central guide](CentralGuide.md). |
| Lemma 2.3 | `Construction.SideLemma B` | [`side_lemma`](../SideLemma.lean) proves it for every natural $B$. See [the side guide](SideGuide.md). |

The common constants are chosen before the large scale $\sigma$. Each estimate then holds for all sufficiently large $\sigma$. This order allows `eventual_paperLaw` in [Assembly1.lean](../Assembly1.lean) to choose a common scale and apply the lemmas to each other's outputs.

## Exact cancellation

1. [AtomicAssembly.lean](../AtomicAssembly.lean) relates the absolute moment to the characteristic function. For $Y=\sigma X$ with characteristic function $\phi$, the difference from the Gaussian mean absolute sum is $-I_n(\phi)/\pi$. For $S_n=\sum_i X_i$ the difference is $-I_n(\phi)/(\pi\sigma)$, as in Section 2.2.
2. [IntervalSplit.lean](../IntervalSplit.lean), [ExplicitRows.lean](../ExplicitRows.lean), [RescaleRows.lean](../RescaleRows.lean) and [RescaleIntervals.lean](../RescaleIntervals.lean) partition the integral, track the integer translates and rescale the variables. [MainIntegral.lean](../MainIntegral.lean) combines the central term with the returned mass.
3. [Assembly1.lean](../Assembly1.lean) defines the residual sequence $r_n=-\sigma I_n(\phi_0)/2$. The central and return estimates imply the size bound required by the side lemma. The added intervals are disjoint from each other and the original profile. They contribute exactly $2r_n/\sigma$.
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

## Independent statement checks

The module [MathlibWalkStatement](../MathlibWalkStatement.lean) imports only mathlib. The proofs in [CompareWalk](../CompareWalk.lean) inhabit its targets by direct conversion. [KernelAudit](../KernelAudit.lean) also checks the source modules of the constants in the five expanded probability statements. These include the two [walk corollaries](../WalkCorollaries.lean).

[ReadTheorem.lean](ReadTheorem.lean) prints the statements, proof terms for the main implications, and transitive axiom reports. Compare the [recorded output](../verification/statements.txt) with the [reproduction instructions](../CHECKS.md).

## Further claims in the introduction

| Claim | Supplementary theorem |
|---|---|
| The two experiments give mutually singular sum laws at every time, with the same first absolute moment | [`theorem1_sum_laws`](../../transparency/formal/SumLaws.lean) |
| The characteristic function has a negative leading correction near zero for the same law as Theorem 1 | [`CentralWalk.walk_asymptotics`](../../transparency/formal/CentralWalk.lean) |
| The central loss has order $n^{-J-1/2}$ at a fixed scale, with the sign and coefficient in Section 3 | [`CentralLimit.central_asymptotics`](../../transparency/formal/CentralLimit.lean) |
| The two numerical inequalities in Appendix A hold together precisely at base five | [`BaseChoice.base_five_iff`](../../transparency/formal/BaseFive.lean) |

The [supplementary driver](../../transparency/formal/check.py) builds and replays these results against the pinned project.

## The weight of the first grid

[Section 5](../../paper/05_Harmonic_equations.tex) starts with the signed inverse-square sum over integers prime to five. [SiteWeights.lean](../SiteWeights.lean) defines `SectionFive.Scale.Wstar`. [SiteRatios.lean](../SiteRatios.lean) chooses the grid so that `S.W 0 = Wstar / 2`. The [supplementary evaluation](../../transparency/formal/ZetaWeight.lean) gives $W_*=8\pi^2/25$ and $W_0=4\pi^2/25$. In [Section 3.2](../../paper/03_Central_and_side_intervals.tex), [SideWeights.lean](../SideWeights.lean) uses the same Basel identity to bound the side terms by $4/27$.
