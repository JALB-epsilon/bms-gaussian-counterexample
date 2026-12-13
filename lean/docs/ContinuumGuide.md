# The correction across each frequency interval

The return frequencies account for a power law when the frequency is at the center of a period cell. Inside a cell the inverse-square weights change. Section 9 prescribes one analytic correction to the logarithmic rates so that the same power law holds at every offset in a neighborhood of zero.

The modules below use the namespace `SectionNine` unless stated otherwise.

## Normalization and target

For an integer scale $g$, the offset is $5^{-g}z$ if $g\ge0$ and zero if $g<0$. The sites are the integers $m$ not divisible by five. Write $p=2\log(5)/J$ and $s_\xi=-Jp+2\pi i\xi$. The correction changes the rate $Z(m)$ to $Z(m)e^{p d_g(m,z)}$.

In [`ContinuousMellin`](../ContinuousMellin.lean), `relError` is the change in the symmetric pair of inverse-square weights relative to $m^{-2}$. `ContinuousMellin.Q` is the normalized Fourier transform of the change in the profile in logarithmic time. Its numerator contains
$$
 \sum_g e^{-2\pi i g\xi}
 \sum_{5\nmid m}\frac{e^{s_\xi h(m)}}{m^2}
 \big[(1+e_{gm}(z))e^{s_\xi d_g(m,z)}-1\big].
$$
The desired equation is $\mathcal Q(z,d)(\xi)=0$ at every real $\xi$. The theorem `ContinuousMellin.fourier_difference_Q` identifies the Fourier transform including the gamma factor. The theorem `ContinuousMellin.zero_difference` then yields equality of the profiles. The input `ReturnBridge.PowerData` in [`ReturnBridge`](../ReturnBridge.lean) records both the original integer harmonics and this continuous correction.

## Band estimates

At dyadic scale $K=2^k$, let
$$
 (\psi_Ku)^\vee(y)=\int_{\mathbb R} e^{2\pi i y\xi}\psi_K(\xi)u(\xi)\,d\xi .
$$
The proposition `Bound ψ u D` means that $u$ is continuous, $D\ge0$, and
$$
 |(\psi_Ku)^\vee(y)|\le D/[K^4(1+|y|)^2]
 \qquad(k\ge0,\ y\in\mathbb R).
$$
It expresses a norm estimate by its defining inequalities. This simplifies the passage to limits. `Bands` supplies the even partition of unity, support and derivative bounds. `Symbol` requires four derivatives and bounds the scaled derivatives on the band.

## Verified steps

| Module | Result |
|---|---|
| [`NineBands`](../NineBands.lean) | `Bound.eval` proves the uniform bound on $u$ by Fourier inversion and summation over bands. `Bound.limit` passes the estimated inequalities to continuous pointwise limits by dominated convergence. |
| [`NinePicard`](../NinePicard.lean) | `Contraction.solve` gives existence, uniqueness, a quadratic bound and a uniform geometric rate from the starting and contraction estimates. `holomorphic_limit` preserves pointwise holomorphy on an open parameter set. |
| [`NineAnalytic`](../NineAnalytic.lean) | `differentiable_integral` uses Cauchy's estimate on smaller disks to justify differentiation under the integral. `analytic_sample` applies it to compactly supported inverse transforms. |
| [`NineSamples`](../NineSamples.lean) | `Scheme.lift_holo` and `Scheme.lift_paired` transfer holomorphy and conjugation to the sampled displacements. `SampleBounds.samplesOn` produces the interface for [`SectionTen`](../SectionTen.lean) from the sample bound and the properties of the solution. |
| [`NineQ`](../NineQ.lean) | `Q_holo` proves normal convergence and holomorphy at each real frequency. `Q_even` and `Q_hermitian` establish the symmetry of the actual operator. |
| [`NineCorrection`](../NineCorrection.lean) | `System.Estimates.solve` solves the continuous equation by iteration. `System.Estimates.outputs` gives `ReturnBridge.PowerData` and `SectionTen.SamplesOn` for the same displacement. |
| [`NineConvolution`](../NineConvolution.lean) | `single_band` estimates convolution with a fourth-order decaying kernel on a single band. |
| [`NineMultiplier`](../NineMultiplier.lean) | `Bands.kernel` bounds the inverse transform of a scaled symbol restricted to a band. `Bound.mul_part` gives a multiplier estimate in the same weighted norm using the finitely many overlapping bands. |
| [`NineSampleBound`](../NineSampleBound.lean) | `Cutoffs.estimates` applies the multiplier estimate to obtain the decay of the samples at every node. |
| [`NineSymbol`](../NineSymbol.lean) | `ScaledAt` records derivative estimates at one point. The module proves addition and product rules for band symbols and the zero estimate on open sets of vanishing. |
| [`NineTaper`](../NineTaper.lean) | A smooth function equal to one through radius one and zero from radius $4/3$ supplies a common bound on the derivatives of all its dilates on active bands. |
| [`NineCutoffs`](../NineCutoffs.lean) | `partition_bands` constructs the even partition by telescoping. `grid_samples` uses explicit low- and high-frequency cutoffs to bound all samples given the weighted grid sum. |
| [`NineTree`](../NineTree.lean) | `hierarchy_samples` combines `grid_samples` with `SectionFive.Scale.tree_summable` from [`SiteFamily`](../SiteFamily.lean). `owner_inner` assigns every inner class to its unique last outer class. |
| [`SevenSymbols`](../SevenSymbols.lean) | `Dominant`, `SiteBounds` and `Exterior` state shared derivative and summability estimates for Section 7. `P` is the normalized mass of a signed level. `T` removes the common translation and the location of a grid point from the term for one integer. |
| [`SevenCost`](../SevenCost.lean) | `Cost.kernel` adds symbol bounds over all representatives at one point. `SiteBounds.error` subtracts the principal term only at the designated integer. |
| [`NineBudget`](../NineBudget.lean) | `System.Bounds.estimates` gives the contraction from the three operator bounds at radii $N^{-20}$ and $N^{-16}$. |
| [`NineNormal`](../NineNormal.lean) | `System.normal_equation` proves local uniform convergence in frequency. The exponential of a real affine function is bounded by its endpoint values. `System.total_equation` and `System.total_higher` justify the double sums and subtraction. |
| [`NineRearrange`](../NineRearrange.lean) | `Normal.probe_sum` passes the sum through the band integral. `Lattice.split` regroups by level, sign, scale and lattice point and separates the terms outside all classes. |
| [`NineGrid`](../NineGrid.lean) | `Lattice.group_bound` and `Lattice.group_delta` give the lattice estimate for one signed level. The second permits subtraction of the principal term at the anchor. |
| [`NineLayout`](../NineLayout.lean) | `Layout` combines Section 5 grids and Section 7 estimates. `Layout.wave_series` verifies both phase cancellation and the factor $1/n_\ell$. `Layout.mass_four` controls the weight $K^4h_\ell^*$. |
| [`NineLevels`](../NineLevels.lean) | `Layout.principal_sum` sums the principal terms under each band integral. `Layout.level_sum` uses the common summable weight before taking the supremum. |
| [`NineSampling`](../NineSampling.lean) | `Layout.principal_cancel` cancels the sample phase. `Layout.sampling_split` separates the principal term from shifted copies of the input. |
| [`NineLinear`](../NineLinear.lean) | `Layout.linear_bound` proves the $N^{-10}$ bound on the linear error from the diagonal term, shifted copies and discrepancy at the sites. |
| [`NineCauchy`](../NineCauchy.lean) | `ComplexBand.symbol` estimates four scaled derivatives by Cauchy's formula on a complex disk of radius $K/64$. The disk avoids the zero of $s$. |
| [`NineRemainder`](../NineRemainder.lean) | `ComplexBand.higher_symbol` uses the derivative with respect to the displacement on a convex disk. `ComplexBand.origin_symbol` treats the term $e_{gm}/s$. |
| [`NineGrowth`](../NineGrowth.lean) | `Layout.higher_symbol` shows that the higher-order term costs at most one extra factor of $e^{1+K/n_\ell}$ on the profile ball. |
| [`NineHigher`](../NineHigher.lean) | `Layout.higher_bound` proves the Lipschitz estimate, specialized to two inputs of norm at most $N^{-20}$. |
| [`NineInitial`](../NineInitial.lean) | `Layout.initial_group` uses the extra inverse square of the site and the size of the grid representatives to control the initial error. |
| [`NineExterior`](../NineExterior.lean) | `Layout.exterior_bound` estimates the remaining sites with a one-point grid. Keeping the translation by $g$ in its phase avoids differentiating that phase. |
| [`NineConclusion`](../NineConclusion.lean) | `Layout.estimates` derives both contraction bounds. `Layout.solve` gives the branch. `Layout.outputs` combines it with the integer harmonic equations. |
| [`NineLine`](../NineLine.lean) | `lineBounds` discharges the real-line condition of [`BandConstruction`](../BandConstruction.lean) from the Section 7 symbol estimates. `eventually_lineBounds` gives a common threshold for the grid size. |
| [`SevenAnchor`](../SevenAnchor.lean) and [`SevenSites`](../SevenSites.lean) | `SectionSeven.anchor_difference` proves the $N^{-14}$ anchor error. `SectionSeven.site_estimates` combines it with [`OffAnchorCost`](../OffAnchorCost.lean) for every last class. |
| [`NineConcrete`](../NineConcrete.lean) | `eventually_concrete` uses the actual Section 7 envelope, anchor and exterior estimates and gives `LineBounds` uniformly over the trial displacements. |

The sample for a signed node $(\ell,r,\tau)$ is
$$
 e^{-i\tau a v_\ell}(\theta_\ell u)^\vee(g-r/n_\ell).
$$
The grid supplies disjoint residue classes and an involution that reverses the sign. The sample is constant on its class and zero outside the union of the classes. The argument `H ℓ` of `SampleBounds` is the weight $h_\ell^*$ in (9.3). It equals one for $\ell=0$ and $n_\ell^{-4}$ thereafter. The sum of these weights divided by the corresponding powers of $\rho$ is the summability condition in Section 10.

## Input to the final theorem

The theorem `SectionNine.lineBounds` uses one Section 5 scale and sign choice, one probability measure, $J\ge N^{200}$, and `SectionSeven.Dominant`, `SectionSeven.SiteBounds` and `SectionSeven.Exterior`. The concrete proofs come from [`EnvelopeDominant`](../EnvelopeDominant.lean), [`SevenSites`](../SevenSites.lean) and [`ExteriorEstimate`](../ExteriorEstimate.lean).

The theorem `SectionNine.eventually_concrete` in [`NineConcrete`](../NineConcrete.lean) gives one threshold in $N$ for a fixed displacement constant $D\ge0$. It takes `S.DensityInputs J δ`, `S.Balanced s` and `SectionEight.Small S D δ`. The latter states $|\delta_{0r}|\le DN^{-20}$ and $|\delta_{\ell r}|\le DN^{-20}/n_\ell$ for $\ell\ge1$. The conclusion is the real-line condition of [`BandConstruction`](../BandConstruction.lean) for the specific law `S.eta s J δ`. The integer equation selects the trial displacement for which the harmonic conditions hold.

The disk proof uses Cauchy's estimate for the derivatives of the nonlinear factor. The exterior proof keeps the translation by $g$ in the phase and uses the grid lemma with $n=1$. These choices yield the estimates used in Section 9 of the paper.

The global proof in [`CircleEvidence`](../CircleEvidence.lean) applies the estimate to every trial displacement built from Section 8. Its theorem `band_inputs` combines this with `integer_band_estimates` from [`CircleAssembly`](../CircleAssembly.lean). In [`BandConstruction`](../BandConstruction.lean), `BandInput.harmonics` uses the continuous estimate at the discrete fixed point. This gives `AbsoluteMoment.Atomic.harmonic_construction` and supplies the last harmonic premise of `AbsoluteMoment.Atomic.theorem11` in [`Counterexample`](../Counterexample.lean).
