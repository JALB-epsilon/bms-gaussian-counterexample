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

The sample for a signed node $(\ell,r,\tau)$ is
$$
 e^{-i\tau a v_\ell}(\theta_\ell u)^\vee(g-r/n_\ell).
$$
The grid supplies disjoint residue classes and an involution that reverses the sign. The sample is constant on its class and zero outside the union of the classes. The class weight $H_\ell$ in `SampleBounds` accounts for decay at higher levels. The sum of these weights divided by the corresponding powers of $\rho$ is the summability condition in Section 10.

## Sampling and the linear estimate

The concrete grid in [NineCutoffs.lean](../NineCutoffs.lean) supplies the cutoff functions. The theorem `grid_samples` derives the quantitative sample bound once the weighted grid sum is supplied. [NineSampling.lean](../NineSampling.lean) controls the contribution from shifted frequencies. In [NineLinear.lean](../NineLinear.lean), `Layout.linear_bound` proves the linear estimate from the envelope and site assumptions in [SevenSymbols.lean](../SevenSymbols.lean).

The fixed-point proof needs all components of `System.Estimates`, including the initial error and a Lipschitz bound on the nonlinear term. The entries of `BandInput` must hold simultaneously for the same law on the units. See [the construction guide](Construction.md).
