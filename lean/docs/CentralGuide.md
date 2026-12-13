# The central profile in Lean

The theorem `AbsoluteMoment.Atomic.Central.central_lemma` in
[`CentralConclusion.lean`](../CentralConclusion.lean) proves the central estimate used by the assembly
theorem. Its only hypothesis is `1 ≤ j`. The conclusion is exactly
`AbsoluteMoment.Atomic.Construction.CentralLemma j`.

The modules follow Lemma 2.2 and the first part of Section 3. They
use the namespace `AbsoluteMoment.Atomic.Central`. The paper uses one
profile for all positive integers $n$ at a given scale $\sigma$.
The formal statement preserves that order of quantifiers.

## Normalization

For $j\geq1$, put
$$
 J=2j+\tfrac12,\qquad \beta=J+1,\qquad p=2\beta=4j+3,\qquad
 \alpha=p+2,\qquad m=\alpha+1.
$$
The shared definitions in [`ThreeEstimates.lean`](../ThreeEstimates.lean) set $B=10j+16$,
$A=1000\log\sigma$, $W=16\sqrt{\log\sigma}$, and
$\kappa=c_D/(4\pi^2\sigma^2 A^J)$. The central variable is $w=\sigma v$.
For fixed $c_D>0$, the analytic inverse below is independent of $\sigma$
and $n$. All restrictions on $\sigma$ hold for sufficiently large
$\sigma$.

The function `centralKernel Φ n w` in [`RescaleIntervals.lean`](../RescaleIntervals.lean) is
$$
 \frac{\Phi(w)^n-e^{-nw^2/2}}{w^2}.
$$
Lean assigns zero to this quotient at $w=0$. The value at a single point
does not affect the integral. The germ estimate gives absolute
integrability. The theorem `central_equation` in [`CentralEquation.lean`](../CentralEquation.lean)
constructs the profile and proves
$$
 \left|\int_{\mathbb R}\mathrm{centralKernel}\,\Phi\,n\,w\,dw+
 \kappa n^{-J}\int_{\mathbb R}\Phi(w)^n\,dw\right|\leq\sigma^{-25n}.
$$

## Construction in proof order

1. [`CentralLayers.lean`](../CentralLayers.lean) proves `Layers.power` and `Layers.weighted`.
   A level $e^{-u}$ cuts out an interval $(-V(u),V(u))$. The
   Gaussian interval has radius $\sqrt{2u}$. Integration over the two
   strips between their endpoints gives twice the reciprocal difference
   $1/V(u)-1/\sqrt{2u}$. The negative of the central integral equals
   the Laplace integral of this difference against $2ne^{-nu}\,du$.
   The strips have one sign. The proof checks integrability before
   interchanging the integrals.

2. [`CentralLaplace.lean`](../CentralLaplace.lean) proves `laplace_volterra` for all positive
   transform rates. Convolution on the positive half-line with
   $u^{J-1}$ multiplies the transform by $\Gamma(J)n^{-J}$.
   The theorem `Layers.cancellation` reduces the desired error estimate
   to the reciprocal equation through $56\log\sigma$. On the remaining
   levels, split $e^{-nu}=e^{-nu/2}e^{-nu/2}$. The first factor is at
   most $\sigma^{-28n}$. Evaluate the second transform at rate $n/2$.
   Once $\kappa W\leq1$, the resulting coefficient is at most
   $4(2^J+1)$. Taking $\sigma^3$ larger than this fixed constant
   gives the stated bound.

3. [`CentralSeries.lean`](../CentralSeries.lean) and [`CentralVolterra.lean`](../CentralVolterra.lean) solve the local
   equation by a convergent series. With
   $$
    K_i=\frac{2}{\Gamma(J)}
       \int_0^1(1-r)^{J-1}\sqrt r\,r^{\beta i}\,dr,
   $$
   set $h_0=1$ and
   $h_{n+1}=-\sum_{i=0}^n h_i K_{n-i}h_{n-i}$.
   `coeff_bound` uses Catalan numbers to obtain
   $|h_n|\leq(4K_0)^n$. `solution_identity` justifies the Cauchy
   product. `H_equation` proves the integral identity for $H(z)=H_0(z)=\sum h_n z^n$
   on $4K_0|z|<1$. This gives $H(0)=1$, $H'(0)=-K_0<0$.
   The paper obtains the same branch by contraction.
   The positive integral $K_0$ controls the sign and size estimates.
   The identity
   $$
    K_0=a_J=\frac{2\Gamma(3/2)}{\Gamma(J+3/2)}
   $$
   follows by Euler's beta integral. [`CentralCoefficient.lean`](../CentralCoefficient.lean) proves
   it as `moments_zero_eq` and gives the corresponding derivatives
   `H_deriv_gamma` and `Branch.tangent_gamma`.
   `radius_equation` substitutes $s=ur$ and proves
   $$
    \frac1{V(u)}-\frac1{\sqrt{2u}}
       =\frac{\kappa}{\Gamma(J)}\int_0^u (u-s)^{J-1}V(s)\,ds,
    \qquad V(u)=\sqrt{2u}\,H(\kappa u^\beta).
   $$

4. [`CentralBranch.lean`](../CentralBranch.lean) proves `exists_branch`. The map
   $z\mapsto zH(z)^p$ has derivative one at zero. Its analytic inverse
   $b$ gives $D(z)=H(b(z))^{-2}$. Thus
   $D(zH(z)^p)H(z)^2=1$ and $D'(0)=2K_0$.
   The proof chooses a small interval on which $D$ increases and
   $1\leq D\leq2$.

5. [`CentralProfile.lean`](../CentralProfile.lean) uses $T=64\log\sigma$, $y=w^2/2$ and
   $\chi(s)=\mathrm{smoothTransition}(3-2s)$. This smooth cutoff
   equals one through $s=1$ and zero from $s=3/2$ onward. Its
   support leaves room inside $[-W,W]$ for a multiplier controlled
   only on that interval. The profile is
   $$
      \Phi(w)=\chi(y/T)e^{-yD(\kappa y^\beta)} .
   $$
   `Data.level` proves the prescribed radii through $u=T$.
   `Data.germ` gives $\Phi(w)-e^{-w^2/2}=O(|w|^\alpha)$.

6. [`CentralLevels.lean`](../CentralLevels.lean) defines `actual` as the supremum of the
   nonnegative half of a superlevel set. It proves measurability, the
   exact formula below $T$, and the bounds required on the remaining
   levels. `Data.equation` applies the cancellation theorem.
   [`CentralEquation.lean`](../CentralEquation.lean) verifies the scale restrictions and supplies
   a single profile for every $n$.

## Fourier estimates

The inverse convention in [`RescaleRows.lean`](../RescaleRows.lean) is
$$
 \check f(y)=\frac1{2\pi}\int_{\mathbb R} e^{-iwy} f(w)\,dw.
$$
The transforms `whole` and `half` omit $1/(2\pi)$ until the final
normalization.

* [`CentralShape.lean`](../CentralShape.lean) proves `Data.decomposition` exactly. Set
  $a=\kappa/2^\beta$, $x=w/W$, $q_1=aW^p$, and
  $q_2=aW^{p+2}/2$. Two divided differences factor the correction as
  $$
   \Phi(w)=\chi(2x^2)e^{-w^2/2}-
     \frac a2 |w|^\alpha e^{-w^2/2}F(q_1,q_2,|x|).
  $$
  The factor $F$ is smooth on a fixed compact parameter box and
  $F(q_1,q_2,0)=2K_0$. This exact identity combines the leading
  correction and the Taylor remainder in the paper.

* [`CentralSmooth.lean`](../CentralSmooth.lean) and [`CentralProduct.lean`](../CentralProduct.lean) bound all required
  derivatives by compactness, dilation and the product rule.
  `Localized.multiply` uses only the multiplier's derivatives on
  $[-W,W]$. The vanishing of the cutoff near both ends justifies
  taking derivatives on the whole line.

* [`CentralGaussian.lean`](../CentralGaussian.lean) bounds derivatives by a constant times
  $e^{-w^2/8}$. `cutoffError_controlled` pays $e^{-T/8}$ to
  remove the Gaussian cutoff. `terms_vanish` and `terms_boundary`
  give the one-sided derivatives at zero.

* [`CentralIBP.lean`](../CentralIBP.lean) proves `Controlled.half_leading` by integration
  by parts. For the positive half-line transform $H_+(f)$, if all
  lower derivatives vanish at zero, then
  $$
     (iy)^{\alpha+1}H_+(f)(y)
       = f^{(\alpha)}(0)+H_+(f^{(\alpha+1)})(y).
  $$
  [`CentralDecay.lean`](../CentralDecay.lean) proves `freq_sign` and `lower_half`.
  Since $\alpha+1=4j+6$, the phase power is $-|y|^{\alpha+1}$.
  The boundary term is positive. Subtracting the cusp transform gives
  the positive tail of the inverse profile. One more integration by parts
  bounds the remainder uniformly.

* [`CentralTransform.lean`](../CentralTransform.lean) proves `whole_gauss`, `whole_split` and `inverse_upper`.
  The two half-line transforms use frequencies $y$ and $-y$.
  This keeps the equation valid for a multiplier that is asymmetric.

* [`CentralLower.lean`](../CentralLower.lean) proves `inverse_lower`. For bounded frequencies,
  the negative part is bounded by a fixed multiple of $\kappa$ times
  the Gaussian. For large frequencies the signed boundary term gives
  a positive multiple of $\kappa(1+|y|)^{-m}$. The proof combines
  these bounds before choosing $\sigma$.

* [`CentralWindow.lean`](../CentralWindow.lean) proves `eventual_arguments` and
  `eventual_cutoff_small`. The parameters $q_1,q_2$ tend to zero
  and $e^{-T/8}/\kappa\to0$. The latter ratio is a fixed constant
  times $(\log\sigma)^J/\sigma^6$.

* [`CentralConclusion.lean`](../CentralConclusion.lean) proves `branch_estimates` and `central_lemma`.
  The proof first fixes the analytic branch. For each $c_D>0$, it
  then chooses constants $c,C>0$ that work for every sufficiently
  large $\sigma$. The same profile gives the origin, support, germ,
  simultaneous central equations, and all three inverse bounds.

## Scope of the formal result

The shared `CentralEstimates` records the two upper bounds used for
sampling. The unweighted transform takes multiplier one. The other
allows any real multiplier with the prescribed $C^B$ bound and the
weight $w^2$. The generic `inverse_upper` accepts arbitrary powers
and real smooth factors with the stated derivative estimates. The
assembled theorem specializes it to those two cases. The lower bound
is on the real part of the inverse transform.

The proof constructs the central profile without assuming an analytic
solution, a Fourier sign or a cancellation estimate. Lean reports
`propext`, `Classical.choice` and `Quot.sound` for `#print axioms central_lemma`.
The return and side interval constructions are separate parts of the
counterexample.
