# The signed grids and the two Fourier systems

One grid serves the integer equations of Section 8 and the real-frequency equations of Section 9. The grid consists of signed integers prime to five. Each represents one congruence class. The proof assigns the target characteristic values at these integers, estimates all other representatives and sums the errors across levels.

The construction starts in the namespace `SectionFive.Scale`. In the code below, `S` denotes one scale and `s` a choice of signs on the first grid.

## Choice of scales

[SiteScale.lean](../SiteScale.lean) takes a power of two $N\ge64$. The theorem `SectionFive.arbitrarily_large` permits any additional lower bound on $N$. The grid variable `i : ZMod (S.n ℓ)` has representative `i.val` in $[0,n_\ell)$.

| Paper | Lean | Meaning |
|---|---|---|
| $n_\ell,x_{\ell r}$ | `S.n ℓ`, `S.x ℓ i` | $2^\ell N,\ r/n_\ell$ |
| $d_*,e_*,q_\ell$ | `S.d`, `S.e`, `S.q ℓ` | The prescribed ceilings in Section 5.1 |
| $D_{\ell-1}$ | `S.depth ℓ` | Depth inherited from the parent, zero at the root |
| $D_\ell-D_{\ell-1}$ | `S.jump ℓ` | $2d_*+(q_\ell-1)e_*$ |
| $H_\ell,D_\ell,M_\ell$ | `S.H ℓ`, `S.D ℓ`, `S.M ℓ` | Outer depth, final depth, and size $5^{D_{\ell-1}+d_*}$ |
| $W_*,U,W_\ell$ | `Wstar`, `S.U`, `S.W ℓ` | Inverse-square sum, translation, and level weight |
| $k_\ell,L_\ell,t_{\ell+1}$ | `S.k ℓ`, `S.loss ℓ`, `S.increment (ℓ+1)` | Crossing, log weight ratio, and increase in frequency |

[SiteWeights.lean](../SiteWeights.lean) defines the weights and the increasing sequence `S.v`. [SiteRatios.lean](../SiteRatios.lean) proves $W_0=W_*/2$, $W_{\ell+1}=W_\ell e^{-L_\ell}$, and $2\log(5)\,v_0\in (2\mathbb Z+1)\pi$. These formulas fix the leading constant and sign of the zero mode. The same file proves the two-sided scale estimates `loss_bounds` and `inc_bounds`.

[SiteFrequencies.lean](../SiteFrequencies.lean) proves convergence to `S.vInf` and bounds the tail. [SiteReadiness.lean](../SiteReadiness.lean) proves `eventually_ready`. A single threshold yields the estimates on $U,v_\ell,v_\infty,L_\ell,t_\ell$ simultaneously for every level.

## Construction of the integer sites

[SiteGeometry.lean](../SiteGeometry.lean) gives each child $N^{10}$ choices for its increment. Before applying a common sign, the two siblings add multiples of $5^D$ whose multipliers are 1 and 2 modulo five. Thus the parent and the siblings agree modulo $5^D$ and are pairwise distinct modulo $5^{D+1}$. A common sign preserves both statements. A negative parent can have a child whose new digit is zero. For example, $-1+5^D$ has digit zero at position $D$, counting from zero, while $-1$ has digit four there.

[SiteLevel.lean](../SiteLevel.lean) proves `child_inherits` and `child_leaves` using the difference between a child and its parent. [SiteTree.lean](../SiteTree.lean) records these two properties as `inherits` and `leaves`. Section 9 uses the change of residue to keep the classes used for sampling disjoint. [SiteSeparation.lean](../SiteSeparation.lean) controls the first three grids.

[SiteRelations.lean](../SiteRelations.lean) counts nontrivial additive quadruples by fixing three or fewer of their distinct coordinate choices. A nontrivial relation determines one remaining increment. [SiteLevel.lean](../SiteLevel.lean) and [SiteLift.lean](../SiteLift.lean) apply this average to select all digits at a new level simultaneously. Each ordered quadruple of parents has at most sixteen lifts. At the initial transition to level 3 the crude fourth-power bound on the number of parent quadruples suffices. Later levels use the previously proved quadratic bound.

[SiteFamily.lean](../SiteFamily.lean) produces `S.tree s` with the congruences and depths from [SiteTree.lean](../SiteTree.lean). It also proves the following estimates.

* `tree_relative` bounds the relative error in $M_\ell 5^{-x_{\ell r}}$ by $N^{-300}$.
* `tree_size` places the absolute value in $[M_\ell/6,3M_\ell/2]$.
* `tree_separation` separates distinct signed sites by $M_\ell/(100N)$ through level 2.
* `tree_energy` bounds the number of ordered solutions of $m_r+m_s=m_u+m_w$ by $4n_\ell^2$ for $\ell\ge3$.

The signs of the first three grids are tied to their roots. [SiteSigns.lean](../SiteSigns.lean) chooses signs simultaneously for a finite family of tests. [SiteNet.lean](../SiteNet.lean) discretizes the three phases $\theta,5^{D_0}\theta,5^{D_1}\theta$ separately. The small digit coefficients permit mesh $N^{-2004}$, even when the depths are much larger. [SiteBalance.lean](../SiteBalance.lean) proves `S.balanced`. Its one sign assignment bounds every sine sum on the three early levels by $6023\sqrt{N\log N}$.

The sampling weight in [SiteSamples.lean](../SiteSamples.lean) is `S.sampleMass`, equal to one on the first level and $n_\ell^{-4}$ thereafter. The field `S.H` always denotes the outer depth. For $J\ge N^{200}$, `tree_summable` proves summability of the sample weights divided by $\rho^{D_\ell^+}$ with $D_\ell^+=D_\ell+2$, including all sites and both signs.

## Dominant levels in Section 7

[SevenSymbols.lean](../SevenSymbols.lean) defines the common denominator $\mathcal B$, the two normalized branches $P_{\ell\tau}$ and $X_\ell=K/n_\ell$. A Lean band index `k` represents $K=2^k$.

[EnvelopeSeries.lean](../EnvelopeSeries.lean) and [EnvelopeBasic.lean](../EnvelopeBasic.lean) prove convergence, positivity, normalization and the adjacent-level identity. The proof uses
$$
 p_\ell(\xi)=\frac{W_\ell e^{2\pi v_\ell|\xi|}}{\mathcal B(\xi)}
$$
as `S.peak ℓ ξ`. It is the larger normalized branch. The denominator includes both signs. It equals $A_\ell(|\xi|)$ in the paper. At adjacent levels the common denominator cancels exactly.

[EnvelopeBudget.lean](../EnvelopeBudget.lean) gives a telescoping majorant. For fixed $K$, let $b_0=1$ and
$$
 b_\ell=(1+X_\ell)^{-1}-(1+X_{\ell-1})^{-1}\quad(\ell\ge1),
 \qquad E_{k\ell}=\frac{b_\ell}{(1+X_\ell)^6e^{X_\ell}} .
$$
The code calls these quantities `S.allowance k ℓ` and `S.E k ℓ`. The theorem `level_budget` gives $\sum_\ell b_\ell\le2$.

[EnvelopePeak.lean](../EnvelopePeak.lean) and [EnvelopeAbsorption.lean](../EnvelopeAbsorption.lean) control both tails of the sequence of levels. For each fixed natural $r$ and real $C\ge0$, `peak_budget` gives
$$
 (1+X_\ell)^r e^{CX_\ell}\sqrt{p_\ell(\xi)}
 \le C_{r,C}E_{k\ell},\qquad \xi\in J_K,
$$
provided $L_\ell\ge r+C+20$. The uniform lower bound on $L_\ell$ ensures this for all large $N$. The bound holds uniformly on the whole band, so taking the supremum before summing preserves the estimate. Every fixed polynomial loss is absorbed by increasing $C$, since $(1+X)^r\le e^{rX}$ for $X,r\ge0$.

[EnvelopeSlopes.lean](../EnvelopeSlopes.lean), [EnvelopeQuotient.lean](../EnvelopeQuotient.lean) and [EnvelopeDerivatives.lean](../EnvelopeDerivatives.lean) remove the common exponential before differentiating the quotient. The theorem `P_scaled` gives the four scaled derivatives with cost $CN^5(1+X_\ell)^4p_\ell(\xi)$. [EnvelopeDominant.lean](../EnvelopeDominant.lean) supplies the principal and cutoff estimates as `S.dominant`.

## Other representatives and the integer equations

[SiteTails.lean](../SiteTails.lean) sums $m^{-2}$ along an outer class of period $5^{H_\ell-1}$. The constants below absorb the factor of five between the period and $5^{H_\ell}$. After the distinguished site is removed, `ordinary_weight` gives $1500/5^{2H_\ell}$. For representatives with $|m|\ge M_{\ell+1}/10$, `exceptional_weight` gives $1500/(5^{H_\ell}M_{\ell+1})$.

[OffAnchorResidual.lean](../OffAnchorResidual.lean) and [OffAnchorDecay.lean](../OffAnchorDecay.lean) combine the displaced exponent with the larger branch. In equation (7.10), `residual_product_scaled` combines the four-derivative bound $N^8$ with the normalized weight bound $N^5$ to give $N^{13}$. The extra factor for exceptional representatives is absorbed by their total weight. [OffAnchorSymbol.lean](../OffAnchorSymbol.lean) estimates each term. [OffAnchorCost.lean](../OffAnchorCost.lean) sums them with a nonnegative summable majorant. The result `off_cost` gives $CN^{-100}E_{k\ell}$ for each class after removing its distinguished site.

[SiteZeroMode.lean](../SiteZeroMode.lean) handles the constant harmonic. At level zero both phases equal $-1$, so their sum cancels the exterior term $W_*/\mathcal B(0)$. Later levels have total normalized cost at most $60N^{-100}$. [CircleTotal.lean](../CircleTotal.lean) combines this error, the exterior residual and the sum of all level errors. Its theorem `SectionEight.total_band_bound` gives the radius $3R/4$ for $R=N^{-20}$.

## Quantifier order

[ConcreteAssembly.lean](../ConcreteAssembly.lean) chooses a single dyadic grid beyond all the required thresholds and fixes balanced signs. The condition $j\ge N^{200}$ implies $J=2j+1/2\ge N^{200}$. Each admissible trial sequence then determines a displacement and a law on the units. [CircleAssembly.lean](../CircleAssembly.lean) uses the explicit displacement. [CircleEvidence.lean](../CircleEvidence.lean) uses the line estimates from [NineConcrete.lean](../NineConcrete.lean).

The theorem `integer_band_estimates` uses the exact levels and the sum in [CircleLevel.lean](../CircleLevel.lean). This verifies the bound for every admissible trial sequence. [CircleEvidence.lean](../CircleEvidence.lean) proves `band_inputs`, `harmonic_construction` and `returns_lemma`. The two fixed points use the same unit law. In [Counterexample.lean](../Counterexample.lean), `AbsoluteMoment.Atomic.theorem1` applies the reduction with this harmonic construction. The interval argument fixes the increment law before any observation time is chosen.
