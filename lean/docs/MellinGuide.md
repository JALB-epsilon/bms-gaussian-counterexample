# A reader’s guide to the 5-adic return law

The central claim in this part of the proof concerns the law of the increment modulo one. For all sufficiently large $\sigma$, the construction gives a probability $\nu_v$ for each displacement $v$. One Fourier coefficient of $\nu_0$ is nonreal. The weighted sum of the $n$-th powers of the coefficients equals the prescribed power law up to a uniform error for every $n\geq 1$.

The main implication proved here is `SectionTen.returns`. Its conclusion is `AbsoluteMoment.Atomic.Construction.ReturnsLemma j`. The quantifier `∀ᶠ σ in atTop` means that one threshold suffices for all larger $\sigma$. The fields of `ReturnEstimates` give positivity, mass one, continuity in $v$, evenness in $v$, a nonreal coefficient at $v=0$, the uniform return bound, the relative mass formula, and a common bound on all prescribed derivatives. The separate sections on the integer and real harmonic equations supply the hypotheses of this implication.

## Normalizations

* The base is 5, $J=2j+1/2$, $p=2\log(5)/J$, $\rho=e^{-p}$, and $C_\rho=(1-\rho)^{-1}+1/4$. The normalization $\rho^J=5^{-2}$ makes the time exponent $J$.
* `AtomicMellin.Units₅` is the multiplicative group of 5-adic units with its Borel sets. `AtomicMellin.Sites 5` consists of **signed** integers prime to 5. `AbsoluteMoment.Atomic.FiveResidue` represents $\mathbb Z[1/5]/\mathbb Z$ by real numbers in $[0,1)$. `FiveConvolution.depth x` is the least $s\geq0$ for which $5^sx$ is an integer. The zero residue has depth zero.
* Depth $s\geq1$ in the paper usually appears as `n+1` in the code. Thus `UnitHaar.char n q u` is $\exp(2\pi i q[u]_{5^{n+1}}/5^{n+1})$. `PoissonLaw.jump n u` is the same projected residue divided by $5^{n+1}$. The real Fourier transform on the residues uses the positive sign. The Fourier transform in logarithmic time uses the negative sign.
* `ReturnBridge.amplitude σ` is $A=1000\log\sigma$, `ReturnBridge.window σ` is $W=16\sqrt{\log\sigma}$. The two frequency coordinates satisfy $w=\sigma v$ and $z=v/(2\pi)$.

## Section 6. The density and the prescribed rate

Lean defines $\omega$ as Haar probability on the compact multiplicative group of units. It agrees on every residue class with the conditional additive Haar probability in Appendix A. `UnitHaar.unit_integral` shows that an expectation depending only on the projection to depth $n+1$ equals the sum over all residues minus the sum over multiples of five, divided by $4\cdot5^n$. `UnitHaar.cylinder` proves that every primitive projected residue has probability $1/(4\cdot 5^n)$. The proof uses invariance under multiplication by units, the integer lifts of primitive residues and a finite permutation.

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

### Nested classes and prescribed values

In `SectionSix.Tree` the labels on grid $\ell$ are `ZMod (n ℓ) × Bool`. The value `true` selects the given signed integer and `false` selects its negative. This convention also selects a target value or its conjugate. `Tree.outer` is congruence at $H_\ell-1$. `Tree.core` and `Tree.inner` are congruence at $D_\ell$ and $D_\ell+2$ respectively. `Tree.ancestor` states that an outer class is inside each ancestral core. The next-digit exclusion makes all inner cylinders disjoint. `Tree.classify` uses the lower bound on magnitudes and their growth to assign any integer unit either to its last outer class or to the complement of all classes.

`Tree.changeAt` is the difference $B_{\ell r}$ between the target rates $C_\rho e^{p h}$ of a child and its parent, with the initial parent displacement zero. `Tree.Realization` requires a valid density, the principal branch condition, the correct increment on each core and vanishing below $M_\ell/10$. `Tree.Realization.prior_sum` and `.core_prefix` telescope the ancestor responses. `.prescribed` proves that the principal logarithm at each site equals the target displacement. `.nonreal` transports a nonzero imaginary displacement to a nonreal rate. `.rate_last` keeps the last layer and its tail separate. `Tree.continuity` supplies the continuous integer harmonics for a family with continuous layer responses at each integer.

### The first three layers

`RieszDigits.Blocks` takes quantitative bounds on the signed sites, including the separation of distinct digits and the inequality $5M\leq5^e d$ for this separation $d$. A word represents a choice of one digit or zero at each preceding depth. The current digit is nonzero. `Blocks.unique` proves uniqueness of the resulting frequency modulo $5^{H-1+je}$ at step $j$, and `Blocks.isolated` excludes integer units of absolute value below $M/10$. This gives the one-term evaluation `SparseSpectrum.Isolated.at_match` and its norm estimate `.bound`.

`RieszDigits.Blocks.expansion_step` adds the terms whose newest digit is nonzero. `.batch_eq` rewrites this addition as multiplication by the corresponding factor in the Riesz product. `.lower` gives the deficit bound $\gamma=1/8$ for nonnegative factors. `RieszDigits.factor` bounds twice the real part of the site sum by separating the coefficient $-it$ and using the supplied sine estimate on its contribution. `.base_factor` allows the elementary bound on the first grid. The real character pairing is exact.

Let $W=\sum_{0\le j<q}\rho^{H-1+je}$ and $R\ge\max_i|B_i|$. `RieszDigits.average` is the weighted mean $c$ of the three Haar multipliers. `.average_lower` proves $c\ge-1/(4W)$, since only one depth can give the negative multiplier. The general lower bound is $-1/4$. Theorems `RieszDigits.Blocks.layer_partial`, `.layer_other` and `.layer_core` give the responses on an outer class, away from all such classes and on a core. Every nonblank earlier word introduces at least one more small coefficient. `.early_localized` collects the estimates in `SectionSix.Localized`, with error at most $(1-c)R^2/(\gamma W)$ on the chosen class and $R^2/(\gamma W)$ elsewhere. The proof uses the finite scale inequalities in `RieszDigits.Blocks.Factors`. `.early_continuous_coeff` gives continuity in the target coefficients.

### The later layers

The full group for the late layer of depth $D$ is $\mathbb Z/5^D\mathbb Z$. `CyclicModes.coeff` uses the positive character and divides by the cardinality. `CyclicModes.inversion` reconstructs the function using the negative characters. The cyclic modes are additive characters modulo $5^D$ restricted to the units.

The cutoff uses two differences of Fejér numerators. If $K_h(x)=|\sum_{0\le j<h}e^{2\pi i jx/5^D}|^2$, write $T_{a,b}=(K_b-K_a)/(b-a)$. Use $T_{c,d}-T_{a,b}$ with
$$
 a=\lceil M/10\rceil,\quad b=\lfloor M/6\rfloor,\quad
 c=\lceil3M/2\rceil,\quad d=\lfloor2M\rfloor.
$$
The resulting multiplier is real, even and piecewise linear in the short integer frequency. `CyclicModes.Cutoff.plateau` and `.support` give the same passband and support as in the manuscript. Positivity of each $K_h$ and its normalized mean $h$ give normalized kernel norm at most $20$ for $M\ge100$, by `.norm_bound`. `CyclicModes.projection` subtracts the average over the subgroup of order five. This removes every multiple of five and increases the bound by at most a factor two. `CyclicModes.Cutoff.smooth_bound` gives the resulting uniform bound $40t$ for a function clipped at height $t$.

`CyclicModes.Late.real_fourth` uses the count of at most $4n^2$ ordered additive relations on the single-sign grid. It bounds the normalized fourth moment by $64n^2R^4$ for coefficients of modulus at most $R$. `CyclicModes.loss_bound` bounds each Fourier coefficient of the clipping loss by $E=64n^2R^4/t^3$. `CyclicModes.Late.restored` adds back exactly the losses at the $2n$ signed sites. `.bound` gives $40t+2nE$. `.localized` shows that the responses on the outer class are exactly $B_i$ or $-B_i/4$, with response at most $E$ off all classes. The low-frequency response vanishes identically.

`SectionFive.Scale.blocks` and `.late_sites` derive both sets of geometric hypotheses from the specific signed dyadic site construction. `.prescribed` is the array $U+x_{\ell r}-iv_\ell+\delta_{\ell r}$ and `.Admissible` is the displacement bound in the paper. `.layers` defines the actual additions to the density. `.layers_continuous` proves continuity of the response at each integer as the coordinates of this array vary.

### Uniform estimates and realization

`SectionFive.Scale.DensityInputs S J δ` has four fields. The scalar bounds `S.Ready` come from `SectionFive.Scale.eventually_ready`. `S.LargeDensity` is a separate condition on the same base $N$, proved eventually by `SectionFive.Scale.eventually_largeDensity`. The remaining two fields require $J\ge N^{200}$ and `S.Admissible δ`. A choice `hs : S.Balanced s` supplies the simultaneous sine estimates. The existence of such signs is `S.balanced`. The thresholds here are uniform in the displacement array.

The rate coordinate has $1\le pC_\rho\le1+2p$ by `SectionSix.Rate.normalization`. Theorems `.change_error` and `.mixing` bound the first-order error and the error of mixing two exponentials. `.invert` converts a residual $E$ in the rate to a displacement error at most $3E$, under the explicit smallness conditions enforced by the schedule. The proof uses the principal logarithm on the perturbation of one and checks the branch after adding the original target.

For `h : S.DensityInputs J δ` the steps are as follows.

1. `h.mass_lower` proves $W\ge q/2$ through level two. `h.phase_error` gives $|B_{\ell r}+it_\ell|\le3/n_\ell$ for levels one and two. `h.late_size` includes the full depth loss and gives $|\rho^{1-D}B_{\ell r}|\le16 n_\ell^{-.78}$ at later levels.
2. `h.factors hs` discharges the product hypotheses. `h.earlyError_bound` bounds the product error by $1/100$ at levels zero and one and by $N^{-.4}/100$ at level two. `h.earlyError_gap` shows that each of these errors is at most $t_\ell/100$, where $t_0=v_0$. The manuscript proves strict eventual positivity of each product factor. Lean uses the weaker nonnegativity sufficient for the density bound.
3. `S.cost_formula` computes the clipping error as $64\cdot16^4 n_\ell^{-1.09}$. `S.cost_bound` relaxes it to $n_\ell^{-1.01}$ for large $N$. `h.tail_bound` bounds the restored layer by $42n_\ell^{-.01}$. `S.valid_of_bounds` uses the geometric tail and a separate finite bound on the first three compact layers. The later deficit is at most $3/8$, and the three product deficits sum to at most $3/8$.
4. `h.realization hs` gives the actual density layers `S.layerArray s J δ`. The law is `S.eta s J δ`. `h.probability hs` proves mass one. `h.at_site hs` and `h.nonreal hs` identify the displacement and the nonreal rate at every prescribed site. `SectionFive.Scale.harmonic_continuous` allows any topological parameter space with continuous coordinate displacements.

### Representatives away from the sites

`h.small hs` gives $h(m)=0$ below $M_0/10$. `h.exterior hs` gives $|h(m)|\le3$ outside all classes. If $m$ lies in a last class, `h.last_tail hs` bounds the rate tail by $1/n_\ell$ plus $\min(1,t_{\ell+1})/32$ in the exceptional case. This common bound is useful because $t_1$ need not be bounded. `h.quadratic` bounds the error of replacing the mixed rate by the rate at the mixed displacement. Factoring out the parent in the exponential calculation costs $4p|\Delta|^2\le1/n_\ell$ at all levels. `h.other_mixed hs` keeps the factor $1-c$ explicitly.

The test for the imaginary margin is `SectionFive.Scale.DensityInputs.absorption`. It proves $|c|t+3(1-c)E\le t$ whenever $-1/4\le c\le1$, $t\ge0$ and $E\le t/100$. The negative part of $c$ also has a tighter bound `h.lower_multiplier`, which controls possible overshoot of the initial negative real part. In the notation `S.displacementAt s J δ m`, the conclusions are

- `h.other_im hs` gives $|\Im h(m)|\le v_\ell+40/n_\ell+\epsilon_m$, with `S.exceptionAllowance ℓ m` equal to $t_{\ell+1}/8$ precisely for the exceptional representatives.
- `h.other_re_early hs` gives $U-40\le\Re h(m)\le40$. This weaker real bound holds on every level.
- `h.other_re_late hs` gives $|\Re h(m)-(U+x_{\ell r})|\le40/n_\ell$ for $\ell\ge3$.

The corresponding mass bounds on subsets of representatives are `SectionSix.Tree.ordinary_weight` and `.exceptional_weight`. Together these results verify the full Section 6 prescription and its off-site estimates for sufficiently large $N$, given the stated $J$ and displacements. Their quantitative versions use explicit finite inequalities where the paper uses asymptotics.

## Sections 7 and 8. Grid symbols and the exterior

### The shared symbol

`SectionSeven.SiteFactor.identity` rewrites the weighted symbol as the mass ratio $M_\ell^2 e^{-a x}/m^2$, the phase $e^{\tau i a v_\ell}$, the branch probability $P_{\ell\tau}$, and the exponential of $s_\xi$ times the residual $h(m)-(U+x-i\tau v_\ell)$. This identity allows either choice of sign independently of the site. `SectionSeven.exponential_iterate` gives all derivatives in the frequency variable. `.exponential_scaled` bounds the four scaled derivatives by $4096(1+K|z|)^4\exp(\Re(s_\xi z))$.

At the selected representative, `SectionSeven.SiteFactor.anchor_identity` gives
$$
 T_{\ell r\tau}(\xi)
  =(1+e_{\ell r\tau})e^{i\tau a v_\ell}
    P_{\ell\tau}(\xi)e^{s_\xi\delta_{\ell r\tau}},
 \qquad a=2\log5,\quad s_\xi=-a+2\pi i\xi.
$$
Here $\delta_{\ell r,+}=\delta_{\ell r}$ and $\delta_{\ell r,-}=\overline{\delta_{\ell r}}$. The two site magnitudes agree. `SectionSeven.SiteFactor.rounding_bound` proves $|e_{\ell r\tau}|\le10 N^{-300}$ by comparing the inverse square of that magnitude with the ideal inverse square. This identity is the input to the Taylor estimates for the selected representatives.

### The exterior sum

`SectionSeven.outsideSum` sums the normalized contributions over all signed integers prime to five with no last class. Write $B$ for `envelope S.W S.v`. The bound $|h(m)|\le3$ and the first term in $B$ give the factor $\exp(-2\pi(v_0-3)|\xi|)$. `SectionSeven.ExteriorRate.gain_lower` proves $2\pi(v_0-3)\ge100\log N+26$.

For integer frequencies `SectionSeven.ExteriorRate.nonzero` bounds the exterior sum by $C N^{-100}(1+|k|)^{-2}$ for $k\ne0$. At zero `SectionSeven.ExteriorRate.small_entry` gives the exact contribution $1/(m^2 B(0))$ for $|m|<M_0/10$. The tail of the inverse squares then bounds the error in replacing the zero mode by $W_*/B(0)$, where $W_*=\sum_{5\nmid m}m^{-2}=2W_0$ by `SectionFive.Scale.Wstar_eq`. The two estimates give `SectionSeven.outside_bands`, the band bound $C N^{-100}$ after subtracting this single zero mode.

For real frequencies `SectionSeven.ExteriorRate.inv_scaled` and `.carrier_scaled` control the scaled derivatives of $B^{-1}$ and the translated exponential. On a window of scale $K$ the exponential gain contributes $K^{-13}$, which pays for eight powers of $K$ in the product estimate. `SectionSeven.ExteriorRate.symbol` bounds each of the first four scaled derivatives and the function by $C N/(m^2 K^5)$. Summing in $m$ gives `SectionSeven.exterior_estimate`, the real-frequency exterior estimate.

### Exact normalized sum

`SectionSeven.regroup` gives a convergent expansion for every $k\in\mathbb Z$. If $A_{\ell r\tau}$ is the set of integers with that last class and $E(k)$ is the exterior sum, the identity reads
$$
 \frac{e^{-2\pi i k U} F_k}{B(k)}-E(k)
  =\sum_{\ell\ge0}\sum_{\tau=\pm1}\frac1{n_\ell}
   \sum_{r\bmod n_\ell} e^{2\pi i k r/n_\ell}
             \sum_{m\in A_{\ell r\tau}}T_{\ell r\tau}(m,k).
$$
`SectionSeven.IntegerFibers.wave_cancel` cancels the phase $e^{-2\pi i k r/n_\ell}$ inside $T$ with the positive grid character. `SectionSeven.T_summable` proves absolute convergence in $m$ at each node for every real frequency. The proof of `regroup` partitions the absolutely convergent series by its last class. Its `HasSum` conclusion expresses both convergence in the level index and the value of the series. `SectionSeven.split_row` separates each inner sum as the remaining representatives plus the samples at the selected site. This is the exact decomposition used in `SectionEight.row_bound`. These statements assume the balanced choice of signs and `S.DensityInputs J δ` from Section 6. They hold before choosing a displacement that solves the integer harmonic equations.

For the auxiliary weight in Section 7, `S.peak ℓ ξ` divides $W_\ell e^{2\pi v_\ell|\xi|}$ by the full two-sign envelope. This is $A_\ell(|\xi|)$ in Section 7. [ManuscriptPeak.compare](../ManuscriptPeak.lean) also compares it with the normalization that sums only over positive signs. The code budgets the sum over levels through `S.E k ℓ`. Its weighted form `SectionSeven.levelWeight S.n S.E k ℓ` is $1$ at level zero and $1/(1+X_\ell)-1/(1+X_{\ell-1})$ thereafter. Thus `S.level_budget` bounds the total by two. The estimates `SectionEight.level_bound` and `SectionEight.level_sum` use this budget for the same trial measure and the same displacements.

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

`SectionTen.Grid` enumerates signed sites with an involution exchanging signs and positive depths $S_i$. For a site $i$ on grid $\ell$, this depth is $D_\ell^+=D_\ell+2$ in the paper. `SectionTen.SamplesOn` requires the classes modulo $5^{S_i}$ to be disjoint, the samples to be constant on each class and zero elsewhere, and the class values to be analytic, even, and conjugate under reflection for real $z$. The quantitative inputs for $g\geq0$ are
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

## Application to the return lemma

`SectionTen.returns` requires one Borel probability on the units, two-sided primitive-cylinder bounds, a positive constant harmonic and cancellation of every other integer harmonic, a nonreal value of $Z$, the continuous correction equation with its decay and nonvanishing-envelope hypotheses, and the sampled-class assumptions above. For these inputs it constructs the probabilities, the multipliers and the constants in the return lemma. The signed sites and their density come from the Section 5 and 6 results above. The additional inputs to the power-law argument are a displacement array solving the integer harmonic equations and analytic samples solving the real-frequency equation. The fixed point argument for the integer equations uses the exact normalized sum above. The analytic correction uses the real-frequency bounds and separate estimates for the selected sites and other members of each last class. The declarations `AbsoluteMoment.Atomic.integer_band_estimates` and `SectionNine.eventually_concrete` supply these estimates in `AbsoluteMoment.Atomic.band_inputs`. The theorem `AbsoluteMoment.Atomic.harmonic_construction` then supplies the hypotheses, and `AbsoluteMoment.Atomic.returns_lemma` gives the return lemma for every sufficiently large index. The final proof `AbsoluteMoment.Atomic.theorem1` combines this construction with the separately proved central and side estimates.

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
- [`SiteTree.lean`](../SiteTree.lean)
- [`SiteRealization.lean`](../SiteRealization.lean)
- [`RieszDigits.lean`](../RieszDigits.lean)
- [`SparseSpectrum.lean`](../SparseSpectrum.lean)
- [`RieszProduct.lean`](../RieszProduct.lean)
- [`RieszResponse.lean`](../RieszResponse.lean)
- [`RieszFactors.lean`](../RieszFactors.lean)
- [`DensityLayer.lean`](../DensityLayer.lean)
- [`CyclicModes.lean`](../CyclicModes.lean)
- [`CyclicCutoff.lean`](../CyclicCutoff.lean)
- [`CyclicBand.lean`](../CyclicBand.lean)
- [`CyclicFourth.lean`](../CyclicFourth.lean)
- [`CyclicClip.lean`](../CyclicClip.lean)
- [`CyclicRestore.lean`](../CyclicRestore.lean)
- [`SiteDensity.lean`](../SiteDensity.lean)
- [`SiteBalance.lean`](../SiteBalance.lean)
- [`SiteWeights.lean`](../SiteWeights.lean)
- [`SiteReadiness.lean`](../SiteReadiness.lean)
- [`SiteTails.lean`](../SiteTails.lean)
- [`DensityTail.lean`](../DensityTail.lean)
- [`RateCalculus.lean`](../RateCalculus.lean)
- [`DensityInputs.lean`](../DensityInputs.lean)
- [`DensityChanges.lean`](../DensityChanges.lean)
- [`DensityFactors.lean`](../DensityFactors.lean)
- [`DensityRealization.lean`](../DensityRealization.lean)
- [`OtherTails.lean`](../OtherTails.lean)
- [`OtherMixing.lean`](../OtherMixing.lean)
- [`OtherBounds.lean`](../OtherBounds.lean)
- [`SiteSymbolIdentity.lean`](../SiteSymbolIdentity.lean)
- [`AnchorIdentity.lean`](../AnchorIdentity.lean)
- [`ExteriorRate.lean`](../ExteriorRate.lean)
- [`ExteriorBands.lean`](../ExteriorBands.lean)
- [`ExteriorDerivatives.lean`](../ExteriorDerivatives.lean)
- [`ExteriorEstimate.lean`](../ExteriorEstimate.lean)
- [`CircleGrid.lean`](../CircleGrid.lean)
- [`DiscreteEquation.lean`](../DiscreteEquation.lean)
- [`IntegerRegroup.lean`](../IntegerRegroup.lean)
- [`IntegerRows.lean`](../IntegerRows.lean)
- [`EnvelopeBasic.lean`](../EnvelopeBasic.lean)
- [`EnvelopeBudget.lean`](../EnvelopeBudget.lean)
- [`CircleLevel.lean`](../CircleLevel.lean)
- [`ManuscriptPeak.lean`](../ManuscriptPeak.lean)
- [`CircleAssembly.lean`](../CircleAssembly.lean)
- [`NineConcrete.lean`](../NineConcrete.lean)
- [`CircleEvidence.lean`](../CircleEvidence.lean)
- [`Counterexample.lean`](../Counterexample.lean)
- [`PlainStatement.lean`](../PlainStatement.lean)
