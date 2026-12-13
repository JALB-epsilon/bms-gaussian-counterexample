# From the grids to the two harmonic equations

The mathematical target is [Theorem 1.1](../Theorem11.lean). A different law may be chosen for each sufficiently large $j$. The choice of law precedes both the time index and the moment index.

The theorem [`band_inputs`](../CircleEvidence.lean) constructs compatible data for both fixed points. The method first constructs the law on the units at every trial sequence. It bounds both frequency maps uniformly. The discrete solver then chooses one sequence, and the continuous solver works with its measure.

## Dependencies

| Part of the argument | Lean evidence | Scope |
|---|---|---|
| Grids in Section 5 | [SiteFamily](../SiteFamily.lean), [SiteBalance](../SiteBalance.lean), [SiteReadiness](../SiteReadiness.lean) | The sites inherit their parent residue and change the next digit. The first three grids use a common sign for each root family. Later grids control additive relations. |
| Partial increments in (6.4) | [RieszResponse](../RieszResponse.lean), [DensityLayer](../DensityLayer.lean) | The missing fraction $1-c$ controls the contribution of terms with at least two digits. |
| Later grids in Section 6 | [CyclicCutoff](../CyclicCutoff.lean), [CyclicClip](../CyclicClip.lean), [CyclicRestore](../CyclicRestore.lean) | The cyclic multiplier preserves the desired coefficients. The fourth moment bounds the effect of clipping. |
| Positive measure and other representatives | [DensityInputs](../DensityInputs.lean), [DensityRealization](../DensityRealization.lean), [OtherBounds](../OtherBounds.lean) | For balanced signs and the stated scale and displacement conditions, the layers realize the prescribed values. The bounds on real and imaginary parts include the exceptional representatives. |
| Section 7 | [EnvelopeAbsorption](../EnvelopeAbsorption.lean), [SevenSymbols](../SevenSymbols.lean) | The exceptional factor is absorbed in a fractional power of the dominant weight. [SevenSites](../SevenSites.lean) and [ExteriorEstimate](../ExteriorEstimate.lean) prove the bounds on the selected classes and on their complement. |
| Integer frequencies in Section 8 | [Bilateral](../Bilateral.lean), [DiscreteEquation](../DiscreteEquation.lean) | [CircleLevel](../CircleLevel.lean) proves a summable bound at every level. [CircleAssembly](../CircleAssembly.lean) proves the error bound on the whole trial set. |
| Real frequencies in Section 9 | [NineSampling](../NineSampling.lean), [NineLinear](../NineLinear.lean), [NineCorrection](../NineCorrection.lean) | [NineConcrete](../NineConcrete.lean) proves the real-frequency estimates for the same trial laws. The contraction gives the analytic solution at the discrete fixed point. |
| Section 10 and the probability law | [SectionTen](../SectionTen.lean), [Assembly11](../Assembly11.lean), [Reductions](../Reductions.lean) | Lean derives the return estimate, uniform relative positivity, the moments and the identities at every positive integer time. |

## The order of choices

1. [ConcreteAssembly](../ConcreteAssembly.lean) takes one scale above the thresholds for all estimates. [SiteBalance](../SiteBalance.lean) supplies one set of signs. The integer $j$ can then be any sufficiently large index.
2. [CircleAssembly](../CircleAssembly.lean) and [NineConcrete](../NineConcrete.lean) use the same displacement bound. For each trial $u$ they control the two systems for the law `S.eta s J (displacement S u)`.
3. [CircleEvidence](../CircleEvidence.lean) proves `band_inputs`. [BandConstruction](../BandConstruction.lean) solves the integer system and uses the real-frequency estimate at its fixed point. This gives `harmonic_construction` for every sufficiently large $j$.
4. [Reductions](../Reductions.lean) combines the return estimate, central profile and side correction. It chooses the scale $\sigma$ large enough for all three. The [result](../Counterexample.lean) quantifies over $n$ only after choosing the law.

For more detail, see the [signed grids](GridGuide.md), [Mellin calculation](MellinGuide.md), [integer system](IntegerGuide.md) and [real-frequency system](ContinuumGuide.md).
