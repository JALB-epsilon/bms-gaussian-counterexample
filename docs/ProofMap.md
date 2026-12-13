# Proof map for the probability argument

A reader can verify the main statement and its assumptions in three files. [Theorem11.lean](../Theorem11.lean) specifies the law. [Reductions.lean](../Reductions.lean) states the harmonic hypothesis. [BandConstruction.lean](../BandConstruction.lean) gives an alternative proof from quantitative estimates. Run [ReadTheorem.lean](ReadTheorem.lean) to print the declarations in Lean's own notation.

## The random walk

[ExactObservations.lean](../ExactObservations.lean) puts the product law of $n$ copies of a probability $\mu$ on functions `Fin n → ℝ`. The coordinate sum under this law is an iid partial sum. A single $\mu$ occurs outside the quantifier over $n$ in `Theorem11`.

| Field of `PaperLaw j σ μ` | Mathematical meaning |
|---|---|
| `concentrated` | The event $\sigma X\in\mathbb Z[1/5]$ has probability one. |
| `atoms` | Every element of that group has strictly positive mass under the law of $\sigma X$. |
| `asymmetric` | For every $c$, the image of $\mu$ under $x\mapsto 2c-x$ differs from $\mu$. |
| `readings` | The absolute first moment of the coordinate sum is $\sqrt{2n/\pi}$ for every $n>0$. |
| `moments` | For every $k\le4j+4$, $x^k$ is integrable and its integral agrees with that for $N(0,1)$. |
| `cutoff` | The nonnegative integral of the absolute power of order $4j+5$ equals $+\infty$. |

The two moment fields use different integrals. A real-valued Lean integral by itself does not assert integrability. The field `moments` includes this assertion. The field `cutoff` uses the extended nonnegative reals, where infinity is an actual value.

To recover the original normalization, [`PaperLaw.original`](../Theorem11.lean) scales by $\sqrt{\pi/2}$. A Gaussian of positive variance assigns zero mass to the origin. A Gaussian of zero variance with an atom at the origin must be the point mass at zero. Its first observation is zero. The definition [`Counterexample`](../AtomicAssembly.lean) includes both cases.

## The three estimates in Section 2

[ThreeEstimates.lean](../ThreeEstimates.lean) fixes the constants in the proof. For example `order j` is $J=2j+1/2$, `alpha j` is $\alpha=4j+5$, `m j` is the decay exponent $\alpha+1$, and `smooth j` is $B=10j+16$. The theorem `smooth_large` checks the strict lower bound on $B$. The multiplier in the paper is unrelated to the Lean name `m j`.

| Paper | Lean statement | Proof and scope |
|---|---|---|
| Lemma 2.1 | `Construction.ReturnsLemma j` | [The harmonic hypothesis](HarmonicData.md) implies the estimates through [SectionTen.lean](../SectionTen.lean) and [ReturnBridge.lean](../ReturnBridge.lean). |
| Lemma 2.2 | `Construction.CentralLemma j` | [CentralConclusion.lean](../CentralConclusion.lean) proves it for $j\ge1$. See [the central guide](CentralGuide.md). |
| Lemma 2.3 | `Construction.SideLemma B` | [SideLemma.lean](../SideLemma.lean) proves it for every natural $B$. See [the side guide](SideGuide.md). |

The common constants are chosen before the large scale $\sigma$. Each estimate then holds for all sufficiently large $\sigma$. This order allows `eventual_paperLaw` in [Assembly11.lean](../Assembly11.lean) to choose a common scale and apply the lemmas to each other's outputs.

## Exact cancellation

1. [AtomicAssembly.lean](../AtomicAssembly.lean) relates the absolute moment to the characteristic function. Under the paper's sign convention the moment discrepancy is $-I_n/\pi$.
2. [IntervalSplit.lean](../IntervalSplit.lean), [ExplicitRows.lean](../ExplicitRows.lean), [RescaleRows.lean](../RescaleRows.lean) and [RescaleIntervals.lean](../RescaleIntervals.lean) partition the integral, track the integer translates and rescale the variables. [MainIntegral.lean](../MainIntegral.lean) combines the central term with the returned mass.
3. [Assembly11.lean](../Assembly11.lean) defines the residual sequence $r_n=-\sigma I_n(\phi_0)/2$. The central and return estimates imply the size bound required by the side lemma. The added intervals are disjoint from each other and the original profile. They contribute exactly $2r_n/\sigma$.
4. The side function is chosen once for the entire real sequence. Neither the Fourier profile nor the final step law is chosen again when $n$ changes.

## Positive masses and moments

The inverse transform is first computed on each residue class. [ScalarEstimates.lean](../ScalarEstimates.lean) and [ProfileDecay.lean](../ProfileDecay.lean) combine the lower bound on the central transform and the two error estimates. The error is compared to the leading term after factoring out the probability of the residue. This comparison is uniform even for residues of very small mass.

[PhysicalBounds.lean](../PhysicalBounds.lean) transfers the pointwise bounds to positive atoms and summability. In the tails the power is $|x|^{-(4j+6)}$. Multiplication by $|x|^{4j+4}$ leaves a summable square tail, whereas multiplication by $|x|^{4j+5}$ leaves harmonic divergence on a single residue class. [MomentGerm.lean](../MomentGerm.lean) uses the local expansion of the characteristic function with the already established integrability to identify the finite moments.

[PaperConstruction.lean](../PaperConstruction.lean) supplies all fields of `PaperLaw` from the profiles. [Assembly11.lean](../Assembly11.lean) chooses a common threshold for $j$. [Reductions.lean](../Reductions.lean) supplies the central and side lemmas and proves the corollary for any prescribed finite moment order.

## The harmonic systems

The [construction guide](Construction.md) identifies the modules covering Sections 5–10. The [statement transcript](../verification/statements.txt) lists the hypotheses in Lean's notation.

The [guide to the return law](MellinGuide.md) explains how the 5-adic construction gives probabilities on real residue classes. The [integer guide](IntegerGuide.md) covers the compact fixed-point argument. The [continuous guide](ContinuumGuide.md) explains the correction for offsets near zero.

The theorem `theorem11_of_band_estimates` uses `BandInput j` instead of exact cancellation. This input calls for a tree of sites, realizations by layers of a density on the units with continuous increments and a nonreal value, a uniform error bound in the integer bands, and quantitative estimates on the real line. In particular the proof still requires these data for every trial sequence in the prescribed ball and for all sufficiently large $j$. See [the exact input](../BandConstruction.lean).

## Reading a kernel result

The [verification guide](../CHECKS.md) distinguishes source compilation, dependency inspection, native replay and external replay. They test formal derivations. The equivalence between informal notation and Lean expressions is a mathematical check. The explicit fields and normalizations above give a reader the means to do it.
