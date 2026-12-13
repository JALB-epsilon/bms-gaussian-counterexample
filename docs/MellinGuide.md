# A reader’s guide to the 5-adic return law

The central claim in this part of the proof concerns the law of the increment modulo one. For all sufficiently large $\sigma$, the construction gives a probability $\nu_v$ for each displacement $v$. One Fourier coefficient of $\nu_0$ is nonreal. The weighted sum of the $n$-th powers of the coefficients equals the prescribed power law up to a uniform error for every $n\geq 1$.

The main implication proved here is `SectionTen.returns`. Its conclusion is `AbsoluteMoment.Atomic.Construction.ReturnsLemma j`. The quantifier `∀ᶠ σ in atTop` means that one threshold suffices for all larger $\sigma$. The fields of `ReturnEstimates` give positivity, mass one, continuity in $v$, evenness in $v$, a nonreal coefficient at $v=0$, the uniform return bound, the relative mass formula, and a common bound on all prescribed derivatives. The separate sections on the integer and real harmonic equations supply the hypotheses of this implication.

## Normalizations

* The base is 5, $J=2j+1/2$, $p=2\log(5)/J$, $\rho=e^{-p}$, and $C_\rho=(1-\rho)^{-1}+1/4$. The normalization $\rho^J=5^{-2}$ makes the time exponent $J$.
* `AtomicMellin.Units₅` is the multiplicative group of 5-adic units with its Borel sets. `AtomicMellin.Sites 5` consists of **signed** integers prime to 5. `AbsoluteMoment.Atomic.FiveResidue` represents $\mathbb Z[1/5]/\mathbb Z$ by real numbers in $[0,1)$. `FiveConvolution.depth x` is the least $s\geq0$ for which $5^sx$ is an integer. The zero residue has depth zero.
* Depth $s\geq1$ in the paper usually appears as `n+1` in the code. Thus `UnitHaar.char n q u` is $\exp(2\pi i q[u]_{5^{n+1}}/5^{n+1})$. `PoissonLaw.jump n u` is the same projected residue divided by $5^{n+1}$. The real Fourier transform on the residues uses the positive sign. The Fourier transform in logarithmic time uses the negative sign.
* `ReturnBridge.amplitude σ` is $A=1000\log\sigma$, `ReturnBridge.window σ` is $W=16\sqrt{\log\sigma}$. The two frequency coordinates satisfy $w=\sigma v$ and $z=v/(2\pi)$.

## Section 6. The density and the prescribed rate

The Haar probability $\omega$ on the units is defined by normalizing Haar measure on the full compact group. `UnitHaar.unit_integral` shows that an expectation depending only on the projection to depth $n+1$ equals the sum over all residues minus the sum over multiples of five, divided by $4\cdot5^n$. `UnitHaar.cylinder` proves that every primitive projected residue has probability $1/(4\cdot 5^n)$. The proof uses invariance under multiplication by units, the integer lifts of primitive residues and a finite permutation.

For the rate
$$
 Z(y)=\sum_{n\geq0}\rho^n\int (1-\chi_{n+1}(yu))\,d\eta(u)
$$
the exact response to a character in the density follows from `UnitHaar.char_mean`, `UnitHaar.char_prod` and `UnitHaar.increment_character`. For $n\geq1$, the term $\chi_{n+1}(-fu)$ has mean zero and changes $Z(y)$ by $-\rho^n$ times the following multiplier.

| Residue of $y-f$ | Multiplier |
|---|---|
| Divisible by $5^{n+1}$ | $1$ |
| Divisible by $5^n$ only | $-1/4$ |
| All other residues | $0$ |

The contribution at every other depth vanishes. For density one, `UnitHaar.base_increment` gives $C_\rho$ at every integer unit.

`UnitDensity.Valid` describes a sequence of continuous real layers $f_\ell$ with zero means. A summable uniform envelope controls absolute convergence. Another summable sequence controls the negative parts and has sum at most $3/4$. `UnitDensity.Valid.density_lower` gives $1+\sum_\ell f_\ell\geq1/4$, `.probability` gives mass one, and `.cylinders` gives two-sided comparison with $5^{-s}$ for all primitive cylinders. `.rate_series` proves the additive expansion of the actual rate of this new measure.

`UnitDensity.finite_dependence` permits each integer unit to have its own finite cutoff on the contributing layers. It gives continuity of its rate in the perturbation parameter. `UnitDensity.continuous_displacement` and `UnitDensity.continuous_F` then give continuity of the principal logarithmic displacement and of each full integer harmonic. The proof uses a compact subset of the open right half-plane containing all normalized rates, so the summable weights $m^{-2}$ give a common majorant at fixed harmonic index.

## Sections 5 and 9. Two transform identities

`AtomicMellin.padicD_fourier_coeff` computes the Fourier coefficients after periodization in $x=\log t/p$. The terms are weighted by $m^{-2}$, and the logarithmic displacement is $h(m)=p^{-1}\log(Z(m)/C_\rho)$ with the principal logarithm. The $k$-th coefficient is
$$
 \frac{\Gamma(J-2\pi i k/p)}{p} C_\rho^{-J+2\pi i k/p} F_k.
$$
`AtomicMellin.gamma_laplace` justifies the complex-rate integral. `AtomicMellin.padicD_power_law` uses $F_0=\lambda$ and $F_k=0$ for every nonzero signed integer $k$. It gives the coefficient
$$
 c_D=\frac{\Gamma(J)}{p} C_\rho^{-J}\lambda .
$$
Its positivity follows from $\lambda>0$. `AtomicMellin.return_power_law_iff` also proves necessity for the full series indexed by nonzero localized rationals.

For nonzero $z$, the weights and the rates both vary. The family of differences in the coordinate $t=e^{py}/C_\rho$ is continuous and integrable. `ContinuousMellin.fourier_difference_Q` computes its ordinary Fourier transform at every real frequency. The input equation $\mathcal Q=0$ gives the pointwise identity by Fourier inversion in `ContinuousMellin.weighted_eq_original`. `ContinuousMellin.weighted_power_law_near_zero` combines this with the integer harmonic equations on a single disk independent of $t>0$. `ReturnBridge.PowerData` records these two equation systems, a nonvanishing envelope, and the bound $|d_g(m,z)|\leq K|z|^2/(1+|g|)^2$ for all signed scales.

## Section 10. Fourier coefficients of the correction

`SectionTen.Grid` enumerates signed sites with an involution exchanging signs and positive depths $S_i$. `SectionTen.SamplesOn` requires the classes modulo $5^{S_i}$ to be disjoint, the samples to be constant on each class and zero elsewhere, and the class values to be analytic, even, and conjugate under reflection for real $z$. The quantitative inputs for $g\geq0$ are
$$
 |d_g(m_i,z)|\leq W_i |z|^2/(1+g)^2,
 \qquad \sum_i W_i\rho^{-S_i}<\infty .
$$
Here $i$ includes the level, node and sign. In the paper $W_i$ absorbs the constant multiplying $h_\ell^*$.

The calculation stays on the countable residue group. `CylinderFourier.project` convolves with a finite character average supported on the $5^s$ roots of unity, represented additively by $j/5^s$. `.fourier_project` proves that the integer transform is multiplied by the indicator $q\equiv a\bmod 5^s$.

For a class $q\equiv 5^g m_i\bmod 5^{g+S_i}$, all jumps at depths at most $g$ have unit phase. `CylinderFourier.fourier_tail` removes those jumps before projecting. The surviving intensity has mass $\rho^g/(1-\rho)$. This gives the factor $\rho^g5^{-(g+S_i)}$ at conductors at most $g+S_i$. Above that depth, subtraction of a residue from the finite average preserves the conductor. `.resolved_bound` proves the resulting bound by a constant times $\rho^{-S_i}P(x)$, where $P(x)=(\rho/5)^{r(x)}$. `.resolved_fourier` identifies the value at every nonzero integer frequency and `.resolved_zero` handles zero. This argument implements the paper’s change of scale using the tail of the jump intensity.

`SectionTen.SamplesOn.raw` sums the projected coefficients multiplied by $e^{p d_g}-1$. It proves all the fields of `BetaBridge.Raw`, including the exact Fourier equation, zero total mass, local analyticity, reality on real arguments, evenness, and the bound $C|z|^2P(x)$. `BetaBridge.Raw.toBeta` applies the removable singularity theorem to $\beta_z(x)/z^2$. The bound and reality at the origin follow by continuity. `ReturnLaw.Beta` uses this normalized version.

## Section 4. From the rate to the probability law

1. `FiveConvolution.compound_mass` and `.transform_compound` construct the compound Poisson law as
   $$
   e^{-\Lambda}\sum_{n\geq0}\lambda^{*n}/n!,
   \qquad \Lambda=\sum_x\lambda(x).
   $$
   `PoissonLaw.intensity` is the sum of the projected jump laws with masses $A\rho^{s-1}$. Thus $\Lambda=A/(1-\rho)$. `PoissonLaw.law_transform` proves the unperturbed transform $e^{-A\rho^g Z(m)}$ at $5^g m$ directly. The single finite intensity implements independent Poisson counts by their summed convolution series.
2. `FiveConvolution.compound_upper`, `.compound_lower_one` and `.compound_lower_two` count the contributions for fixed jump number and sum the exponential series. `PoissonLaw.exists_cutoff` chooses $s$ with $\rho\leq A\rho^s\leq1$. For depth at most $s$ the lower bound uses two jumps at depth $s+1$ and all other jumps shallower. For larger depth it uses one jump at the target depth and all others shallower. The first case chooses a level strictly above the target, so every first primitive jump leaves a primitive remainder. This avoids a separate count of decompositions at equal depth. `PoissonLaw.CylinderBounds.law_lower` and `.law_upper` give $c A^{-J/2}P(x)\leq\nu(x)\leq C A P(x)$ for every $A\geq1$.
3. `PoissonLaw.CylinderBounds.summable_P` obtains summability of $P$ by applying the lower bound at $A=1$. `PoissonLaw.conv_P` proves $P*P\leq 2P\sum_xP(x)$. `WeightedPerturbation.quotient_diff` and `.quotient_bound` control the series for the perturbation after factoring out $-Az^2$. `.fourier_corrected` and `.corrected_hasSum` give the exact exponential multiplier and total mass one.
4. `AnalyticWindow.eventually_safe` places the complex disk $|w|<W+2$ inside the region of convergence for sufficiently large $\sigma$. `.multiplier_of_disk` applies Cauchy’s estimate on radius-one circles and passes to real derivatives, including both endpoints. `ReturnLaw.Good.ratio` and `.regular` give the requested relative formula and the common derivative bounds. `.positive` proves strict positivity, `.data` packages the extended probabilities, and `.source` proves their transform. The extension uses constant values past the endpoints.
5. `ReturnBridge.symmetric_reindex` identifies the nonnegative scales with all nonzero integer frequencies. `.negative_tail_bound` controls the omitted sum by $C(J)e^{-t/8}$ when $t\geq1$. At $t=An$ this is $C(J)\sigma^{-125n}$. `.WindowData.nonreal` proves that a nonreal rate gives nonreal Fourier values at all sufficiently high powers of five. `.PowerData.returns` combines the estimates, while `.WindowData.integral` passes them into the interval decomposition.

## Exact scope of the implication

`SectionTen.returns` requires one Borel probability on the units, two-sided primitive-cylinder bounds, a positive constant harmonic and cancellation of every other integer harmonic, a nonreal value of $Z$, the continuous correction equation with its decay and nonvanishing-envelope hypotheses, and the sampled-class assumptions above. For these inputs it constructs the probabilities, the multipliers and the constants in the return lemma. The remaining construction problems concern supplying the signed sites, density layers with their prescribed increments and estimates, the solution of the integer harmonic equations, and the analytic samples solving the real-frequency equation. The statement of the return lemma is separate from the central and side estimates and the final assembly of the random walk.

## Source locations

The following modules are in the project Lean directory. The proof names above specify the main declarations within each file.

- [`ThreeEstimates.lean`](../ThreeEstimates.lean)
- [`Mellin.lean`](../Mellin.lean)
- [`ContinuousMellin.lean`](../ContinuousMellin.lean)
- [`ReturnBridge.lean`](../ReturnBridge.lean)
- [`FiveConvolution.lean`](../FiveConvolution.lean)
- [`PoissonLaw.lean`](../PoissonLaw.lean)
- [`WeightedPerturbation.lean`](../WeightedPerturbation.lean)
- [`AnalyticWindow.lean`](../AnalyticWindow.lean)
- [`ReturnLaw.lean`](../ReturnLaw.lean)
- [`BetaBridge.lean`](../BetaBridge.lean)
- [`CylinderFourier.lean`](../CylinderFourier.lean)
- [`SectionTen.lean`](../SectionTen.lean)
- [`UnitHaar.lean`](../UnitHaar.lean)
- [`UnitDensity.lean`](../UnitDensity.lean)
