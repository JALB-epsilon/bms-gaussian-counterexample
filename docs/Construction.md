# From the grids to the two harmonic equations

The mathematical target is [Theorem 1.1](../Theorem11.lean). A different law may be chosen for each sufficiently large $j$. The choice of law precedes both the time index and the moment index.

The short formal route uses [`HarmonicConstruction`](../Reductions.lean). It requires a probability on the 5-adic units, both harmonic identities and bounds that allow the correction to be transformed back to each residue. The longer route uses [`BandInput`](../BandConstruction.lean). It asks for estimates on a set of candidate displacements and constructs the two fixed points.

## Checked components

| Part of the argument | Lean evidence | Scope |
|---|---|---|
| Grids in Section 5 | [SiteFamily](../SiteFamily.lean), [SiteBalance](../SiteBalance.lean), [SiteReadiness](../SiteReadiness.lean) | The sites inherit their parent residue and change the next digit. The first three grids use a common sign for each root family. Later grids control additive relations. |
| Partial increments in (6.4) | [RieszResponse](../RieszResponse.lean), [DensityLayer](../DensityLayer.lean) | The missing fraction $1-c$ controls the contribution of terms with at least two digits. |
| Later grids in Section 6 | [CyclicCutoff](../CyclicCutoff.lean), [CyclicClip](../CyclicClip.lean), [CyclicRestore](../CyclicRestore.lean) | The cyclic multiplier preserves the desired coefficients. The fourth moment bounds the effect of clipping. |
| Positive measure and other representatives | [DensityInputs](../DensityInputs.lean), [DensityRealization](../DensityRealization.lean), [OtherBounds](../OtherBounds.lean) | For balanced signs and the stated scale and displacement conditions, the layers realize the prescribed values. The bounds on real and imaginary parts include the exceptional representatives. |
| Section 7 | [EnvelopeAbsorption](../EnvelopeAbsorption.lean), [SevenSymbols](../SevenSymbols.lean) | The exceptional factor is absorbed in a fractional power of the dominant weight. The interfaces state the full estimates required of the normalized symbols. |
| Integer frequencies in Section 8 | [Bilateral](../Bilateral.lean), [DiscreteEquation](../DiscreteEquation.lean) | The linear grid average and the compact fixed-point step are proved. The latter uses a uniform error estimate for the full map. |
| Real frequencies in Section 9 | [NineSampling](../NineSampling.lean), [NineLinear](../NineLinear.lean), [NineCorrection](../NineCorrection.lean) | The linear estimate uses symbol bounds. The analytic solution uses the full estimates of the system. |
| Section 10 and the probability law | [SectionTen](../SectionTen.lean), [Assembly11](../Assembly11.lean), [Reductions](../Reductions.lean) | Given the harmonic data, Lean derives the return estimate, uniform relative positivity, the moments and the identities at every positive integer time. |

## Remaining obligation

The missing proof on the quantitative route is

```lean
∀ᶠ j : ℕ in atTop, Nonempty (AbsoluteMoment.Atomic.BandInput j)
```

It must provide the witnesses together. In particular the admissible integer displacement must realize the measure on the units, the normalized map must be within $3R/4$ of every trial, and the estimates for the real-frequency correction must use that same measure. A proof of the general fixed-point theorem alone cannot supply this evidence.

See the [printed declarations](../verification/statements.txt). Lean checks that the hypotheses imply the conclusion. The [axiom audit](../KernelAudit.lean) checks the foundations used in that implication. It does not eliminate hypotheses introduced as explicit arguments.
