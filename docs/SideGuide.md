# One side profile for all times

The side profile removes an infinite sequence of small real errors. At time $n$ the same profile appears through its $n$-th power. The proof chooses all its Fourier coefficients together.

Module links below open individual source files.

## Statement and normalization

The theorem `AbsoluteMoment.Atomic.Side.side_lemma` in [`SideLemma`](../SideLemma.lean) proves `Construction.SideLemma B` for every natural number $B$. The statement is in [`ThreeEstimates`](../ThreeEstimates.lean). It holds for all sufficiently large real $\sigma$. Fix $z_0=1$, $|z_q|\le1$ for $q\in\mathbb Z$, and real $r_n$ with $|r_n|\le\sigma^{-9n}$ for every $n\ge1$. Set $\delta=\sigma^{-4}$. One continuous $G$, zero outside $[-1,1]$, satisfies
$$
 \Re\int_{-1}^1 \delta^n G(w)^n
   \sum_{q\in\mathbb Z}\frac{z_q^n}{(\pi/2+2\pi q+w/\sigma)^2}\,dw=r_n
 \qquad(n\ge1).
$$
Its inverse transform obeys
$$
 \left|\frac{1}{2\pi}\int_{\mathbb R}e^{-iwy}G(w)\,dw\right|
 \le C_B(1+|y|)^{-B}.
$$
The constant is uniform in $\sigma,z,r$. The transforms and the side integrand are `inverseRow` in [`RescaleRows`](../RescaleRows.lean) and `sideKernel` in [`RescaleIntervals`](../RescaleIntervals.lean). The latter module accounts for the factor $1/\sigma$ when returning to the unscaled frequency cells.

The interface uses the decay estimate needed for positivity. The proof obtains it by integration by parts in the parameter of the curve. The paper also gives a bound in $C^B$ by differentiating the inverse function. Lean proves `profile_le` separately, which gives $|G|\le1$ for the constructed profile.

## The change of variable

Put $s=B+1$, $A=4\pi K$, $K$ a positive integer. Use a smooth outer window $g$ and a narrower window $h$. The outer window equals one on the support of $h$. The translates of $h$ by multiples of $1/2$ sum to one. Thus
$$
 \int h(t)e^{imAt}\,dt=\tfrac12\,\mathbf1_{\{m=0\}}
 \quad (m\in\mathbb Z).
$$
For real $a=(a_n)_{n\ge1}$, define
$$
 U_a(t)=A^{-1}h(t)\sum_{n\ge1}a_n\sin(nAt),\qquad
 w_a(t)=t+U_a(t),\qquad G_a(w_a(t))=g(t)e^{iAt}.
$$
Lean indexes the coefficients by all natural numbers. The zero mode has no effect and the iteration sets it to zero. If $\sum(1+n)^s |a_n|\le R$ with $R$ small, then $w_a'\ge1/2$. The map fixes both endpoints. The profile is therefore well defined. The radius $R$ is chosen before $K$.

## The diagonal term

Write $B_q=\pi/2+2\pi q$, $p_q=1/(\sigma B_q)$ and $c_n=\Re\sum_q B_q^{-2} z_q^n$. Let $M_n(a)$ be the real integral above with $G=G_a$ and $\delta=1$. For $V=U_a-U_b$,
$$
 \frac{w_a'}{(1+p w_a)^2}-\frac{w_b'}{(1+p w_b)^2}
 =\left(\frac{V}{(1+p w_a)(1+p w_b)}\right)'.
$$
Integrating by parts leaves a factor $-inA$. The term with both denominators replaced by one contributes $n(a_n-b_n)/4$ at a fixed $q$ before multiplication by $B_q^{-2}z_q^n$. The factor $1/4$ is the product of the window integral $1/2$ and the sine coefficient $1/2$. The rest is a sampled Fourier coefficient of
$$
 E_q=V\big[(1+p_qw_a)^{-1}(1+p_qw_b)^{-1}-1\big].
$$
On the period-two interval the sample has index $-4Kn$. Its weight is at least $(1+n)^s$. The weighted absolute sum over $n$ and then $q$ gives a bound $C_{s,K}\sigma^{-1}\|a-b\|_s$ for the error in $(M_n(a)-M_n(b))/n$.

## Proof order in Lean

| Modules | Main statements and their roles |
|---|---|
| [`SideWeights`](../SideWeights.lean) | `diagQ_uniform` proves $c_n\ge4/\pi^2-4/27>0$. `sideQ_series` justifies integrating each cell separately. |
| [`SideSpectrum`](../SideSpectrum.lean), [`SideSequence`](../SideSequence.lean) | `Budget.inverse_pair` bounds the reciprocal product. `Budget.extract_size` bounds sampled Fourier coefficients. `fixed_point` proves convergence in the weighted sequence ball. |
| [`SideJet`](../SideJet.lean), [`SideWindows`](../SideWindows.lean) | `uniform_test_decay` implements repeated integration by parts. `smooth_budget` gives the weighted Fourier bound for smooth compact windows. `inner_moment` proves the exact window identity. |
| [`SideBaseline`](../SideBaseline.lean) | `baseline_estimate` controls the initial single-cell integral by $C_k/[A(1+n)^k]$ for $k\ge1$. |
| [`SideMotion`](../SideMotion.lean) | `small_ball`, `Ready.change` and `profile_decay` control the derivative, the substitution and the inverse transform. |
| [`SideDisplacement`](../SideDisplacement.lean), [`SideTransport`](../SideTransport.lean) | `Size.disp_linear`, `defect_size` and `local_difference` prove the diagonal coefficient and the weighted error estimate. |
| [`SideContraction`](../SideContraction.lean), [`SideLemma`](../SideLemma.lean) | `update_contracts`, `update_small` and `update_solution` establish the Lipschitz bound, the initial bound and the equations at a fixed point. |

The iteration is
$$
 a_n\longmapsto a_n+\frac{4}{n c_n}\bigl(r_n/\delta^n-M_n(a)\bigr).
$$
First choose $K$ large enough to make the baseline small. Then choose $\sigma$ large enough for the prescribed errors and for contraction. The resulting single fixed point gives the identities for every $n$.

## Verification

The command `#print axioms AbsoluteMoment.Atomic.Side.side_lemma` reports `propext`, `Classical.choice` and `Quot.sound`. The theorem has no additional analytic hypotheses. The central and return estimates are separate parts of the counterexample.
