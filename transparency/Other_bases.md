# The same absolute sums on other prime grids

This companion note adapts the [base-five argument](../paper/paper.pdf) to a fixed prime $q$. The [formal construction](../lean/Counterexample.lean) uses five. Lean checks the [digit counts, character sums and grouping identity](formal/BaseFive.lean) below and the [inverse-square weight](formal/ZetaWeight.lean) for general bases. The extension of the analytic estimates to other primes is a paper argument.

Run `python3 transparency/check_bases.py` from the repository root to check the diagram, exact pair counts and finite character sums in bases 2, 3, 5, 7, 8, 9, 11, 13, 17 and 23. The script checks the modified frequency cutoffs in the eight bases at least five.

## Statement

Fix a prime $q$. For every sufficiently large integer $j$ there is a scale $\sigma>1$ and an asymmetric law whose atoms are exactly the points of $\sigma^{-1}\mathbb Z[1/q]$, each with positive probability, and whose total mass on these points is one. If $X_1,X_2,\ldots$ are independent observations from that law and $G$ is standard Gaussian, then

$$
\mathbb E|X_1+\cdots+X_n|=\sqrt{2n/\pi}\quad(n\ge1),\qquad
\mathbb E X_1^a=\mathbb E G^a\quad(1\le a\le4j+4),\qquad
\mathbb E|X_1|^{4j+5}=\infty.
$$

The same law works for every $n$ once $q$ and $j$ are fixed. Its topological support is $\mathbb R$. The arithmetic assertion specifies its set of atoms.

## Grouping digits

Choose an integer $k\ge1$ such that $b=q^k\ge5$. We can take $b=8$ for $q=2$, $b=9$ for $q=3$ and $b=q$ otherwise. Grouping $k$ digits into one changes the scale of the construction without changing the real fractions it can use. Indeed, if $ks\ge r$, then $m/q^r=(mq^{ks-r})/b^s$, and conversely $b^s=q^{ks}$. Hence $\mathbb Z[1/b]=\mathbb Z[1/q]$.

Fix $b$ before taking $N$ sufficiently large, then $J=2j+1/2\ge N^{200}$, then $\sigma$ sufficiently large as in [Section 2](../paper/02_Step_law.tex). Constants and thresholds may depend on $b$. We retain the paper's $p=2\log(b)/J$ and $\rho=e^{-p}$. In the argument below $p$ is a logarithmic scale and $q$ is the prime.

## Residues and Fourier coefficients

Work in $\mathbb Z_q$ with subgroups $b^s\mathbb Z_q$. These form a neighborhood base and their indices are $b^s$. Put

$$
E_b=\mathbb Z_q\setminus b\mathbb Z_q,\qquad
\omega_b=\frac{1}{1-1/b}\,\mathbf 1_{E_b}\,du,
$$

where $du$ is additive Haar probability. The finite description used here is the one in [Appendix A](../paper/11_Appendix_5_adic_integers.tex), with $k$ digits grouped at each step. Use $b\nmid m$ wherever the paper indexes integer units. In particular, $2$ belongs to $E_8$. Requiring $\gcd(m,b)=1$ instead would lose entire classes. Every nonzero integer has a unique expression $b^g m$ with $g\ge0$ and $b\nmid m$.

Writing $\chi_s(u)=\exp(2\pi i [u]_{b^s}/b^s)$, subtraction of the multiples of $b$ from the full sum gives, for $s\ge1$,

$$
\int_{E_b}\chi_s(yu)\,d\omega_b(u)=
\frac{b\mathbf 1_{b^s\mid y}-\mathbf 1_{b^{s-1}\mid y}}{b-1}.
$$

For prime $b$ this is the normalized [Ramanujan sum](https://ramanujan.sirinudi.org/Volumes/published/ram21.pdf#page=2). For $b=q^k$, group the allowed residues $u\bmod q^{ks}$ by $v_q(u)=0,\ldots,k-1$. For integer $y$ the unnormalized character sum is

$$
\sum_{d=k(s-1)+1}^{ks}c_{q^d}(y)
=b^s\mathbf 1_{b^s\mid y}-b^{s-1}\mathbf 1_{b^{s-1}\mid y}.
$$

The prime-power formulas telescope. Additive counting includes the residues divisible by $q$ but indivisible by $q^k$. It requires no inversion of these residues.

In [Section 6](../paper/06_Values_on_the_units.tex) two different depths give zero because their difference, over the higher denominator, has numerator not divisible by $b$. At equal depths the multipliers are $1,-1/(b-1),0$. Thus the exact off-center value $-1/4$ becomes $-1/(b-1)$, whose magnitude is at most $1/4$. The bounds on $c$, the bound $O(q_\ell(1-c))$ on the number of depths without an exact match, and the margin $3t_\ell/4$ survive.

## Site selection and frequency cutoffs

The grid and site construction of [Section 5](../paper/05_Harmonic_equations.tex) uses two increments whose multipliers of the parent period are 1 and 2 modulo the base, before any common sign change. Neither needs a multiplicative inverse. The counting of additive relations is over the integers since the sizes exclude wraparound. Distinct signed frequencies stay distinct modulo $b^{H_\ell-1}$ by the same size comparison, also for even $b$. The scale bounds used there follow from

$$
N^{2000}\le b^{d_*}<b N^{2000},\qquad b^{-e_*}\le N^{-20}.
$$

In particular $L_\ell\ge8000\log N-\log 2$, $L_\ell=O_b(N^{1.02}\log N)$ and $pD_2=o_b(1)$. For $\ell\ge3$, the depth increases by $2d_*$ per level and $2p d_*\le .01\log 2$ for large $N$. Thus $\rho^{1-D_\ell}\ll_b n_\ell^{.01}$. For fixed $b$, separation in the first three grids follows from $|(b^{-x})'|\ge(\log b)/b$ on $[0,1]$.

The normalization in [Section 5](../paper/05_Harmonic_equations.tex) also changes with the base. The signed sum omits the multiples of $b$. Reindexing these multiples by $m=bj$ gives

$$
W_*=\sum_{m\in\mathbb Z,\ b\nmid m}m^{-2}
    =2(1-b^{-2})\zeta(2),\qquad
W_0=W_*/2 .
$$

Use this $W_0$ to choose $U$ at the first level. The ratio $W_\ell/W_{\ell+1}$ is independent of $U$, and $2W_0\cos(a v_0)=-W_*$ still cancels the constant contribution of the unmodified integers. The formula for $W_*$ holds for composite $b$ as well, since the restriction only removes multiples of the whole block base. See `ZetaWeight.signed_weight` in [the Lean calculation](formal/ZetaWeight.lean).

The lower edge of the frequency window must move. Section 5 gives site magnitudes $M b^{-x}(1+O_b(N^{-300}))$ with $0\le x<1$. They can fall below $M/6$ for $b\ge7$. In Sections 6 and 8 replace every lower or exceptional threshold $M/10$ by $M/(2b)$ at the corresponding level. Keep the upper cutoff and use the difference

$$
K_{\lceil3M/2\rceil,\lfloor2M\rfloor}
-
K_{\lceil M/(2b)\rceil,\lfloor5M/(6b)\rfloor}.
$$

At $b=5$ these are the original indices. The multiplier vanishes below $M/(2b)$ and equals one from $5M/(6b)$ to $3M/2$, hence fixes every site for large $N$. The two bounds $(j+i)/(j-i)$ on the kernel norms tend to 7 and 4. Their sum is below 20, uniformly in the level. Averaging translations by $j b^{D-1}$ for $0\le j<b$ projects onto frequencies divisible by $b$ by a finite geometric sum. Subtracting this average keeps exactly the frequencies $b\nmid m$.

In the early products the leading nonzero site digit has size at least $(1-o(1))M/b$ before multiplication by its power of $b$. All lower terms cost $O_b(M b^{-e_*})$ after division by that power. This gives the new lower cutoff. On the first three levels the separation $\gg_b M/N$ of distinct signed digits dominates the same error. The fourth moment and clipping argument at later levels uses only orthogonality on the full cyclic group. The density obtained by adding the three positive products and the uniformly summable corrections is still at least $1/4$.

For a last class of spacing $P=b^{H_\ell-1}$, the weight of the other representatives is $O(P^{-2})$, since the chosen site has size $o(P)$. The tail from $|m|\ge M_{\ell+1}/(2b)$ is $O_b(1/(P M_{\ell+1}))$ by summing inverse squares in that progression. Thus [Section 7](../paper/07_Fourier_estimates.tex) retains both the ordinary and exceptional bounds, including the exponential absorption. In [Section 8](../paper/08_Integer_harmonics.tex) the unchanged integers have total weight $W_*+O_b(M_0^{-1})$. The changes cost only fixed constants in the discrete fixed point and the sampling and contraction bounds of [Section 9](../paper/09_Interval_weights.tex).

## A rate bound uniform over the residue classes

The nearest-root argument in base five need not apply to products of two elements of $E_b$. For example, $2,4\in E_8$ but $8\mid 2\cdot4$. Instead use the density that the construction supplies. The formula for $\omega_b$ gives the constant rate

$$
C_\rho=\frac1{1-\rho}+\frac1{b-1}\quad\text{on }E_b.
$$

Take $\eta$ with $d\eta/d\omega_b\ge1/4$. Each integrand $1-\Re\chi_s(yu)$ is nonnegative. Integrating first against $\omega_b/4$ shows $\Re Z(y)\ge C_\rho/4$ for all $y\in E_b$. The estimate $|Z(y)|\le2/(1-\rho)\le2 C_\rho$ is immediate. This argument applies to every displacement in the allowed ball, since the bound on the density holds throughout that ball. The uniform reference rate gives $pC_\rho=1+O_b(p)$ as required for the interpolation. The density construction itself prescribes increments of $Z$ before taking its logarithm.

Take $J$ large enough that $\rho\ge1/2$, so $C_\rho>2$. The uniform quadratic estimate on the samples in Section 9 lets us shrink a single disk until $|e^{p d_g(m,z)}-1|\le1/16$ for every $m,g$. On that disk

$$
\Re Z_g(m,z)\ge C_\rho/4-2C_\rho/16=C_\rho/8>1/4.
$$

This replaces the only decay estimate that would have required a small prime. It applies before removing the auxiliary negative scales in [Section 4](../paper/04_Return_frequencies.tex).

## Realization of the probabilities

On $H=\mathbb Z[1/q]/\mathbb Z$ use the least block depth $f(u)=\min\{s\ge0:b^s u=0\}$. It is the ceiling of the ordinary $q$-adic conductor exponent divided by $k$. A residue $j/b^s$ with $b\nmid j$ has depth exactly $s$. There are $(b-1)b^{s-1}$ such residues for $s\ge1$. Every target modulo $b^s$ has at least $(b-2)b^{s-1}$ ordered representations as a sum of two such residues. Of the $b$ choices for the first digit of the first summand, only zero and the target digit can be forbidden. Thus the two-jump lower bound and the single-jump estimates of Section 4 apply.

The annihilator of $b^s\mathbb Z_q$ consists of the $u$ with $f(u)\le s$. Hence the indicator of one class has coefficients of magnitude $b^{-s}$ there, and zero elsewhere. We have $f(b^g u)=(f(u)-g)_+$, and $f(u-v)=f(u)$ whenever $f(v)<f(u)$. These facts give the coefficient and rescaling estimates of [Section 10](../paper/10_Fourier_coefficients.tex) with the same weight $(\rho/b)^{f(u)}$. The convolution estimate and the correction relative to each residue mass follow as in Section 4.

The real-variable estimates of [Section 3](../paper/03_Central_and_side_intervals.tex) do not depend on the base. The inversion and moment argument of Section 2 now give the stated law. At every intermediate power $2\pi\sigma q^r$ the characteristic function also tends to one as $r\to\infty$, since the phase of each fixed atom eventually equals one.
