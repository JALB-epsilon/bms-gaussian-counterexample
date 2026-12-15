# A guide to the counterexample

**Jose Antonio Lara Benitez**
Lawrence Berkeley National Laboratory · Department of Statistics, University of California, Berkeley · International Computer Science Institute

[Read the article](paper.pdf) · [Read the source](paper.tex)

## The two normalizations

Professor Philip Ernst brought the question to the author’s attention in the form given on page 1 of *Absolute Moment Problem*. Section 1 asks whether a sequence of independent, identically distributed real variables with $\mathbb E|\widetilde X_1+\cdots+\widetilde X_n|=\sqrt n$ for every positive integer $n$ must be Gaussian. Section 2 compares the sums with those of standard Gaussian steps. Corollary 1 answers Section 1 directly, and Theorem 1 uses the normalization of Section 2. Both questions allow arbitrary laws.

For standard Gaussian steps the sum has the law of $\sqrt n\,G$, where $G$ is standard Gaussian. Its mean absolute value is $\sqrt{2n/\pi}$. Here is the calculation linking the two questions. Choose **one** law from Theorem 1 and put $\widetilde X_i=\sqrt{\pi/2}\,X_i$. For every positive integer $n$,

$$
\mathbb E|\widetilde X_1+\cdots+\widetilde X_n|
=\sqrt{\pi/2}\,\mathbb E|X_1+\cdots+X_n|
=\sqrt{\pi/2}\sqrt{2n/\pi}=\sqrt n.
$$

The steps remain independent and identically distributed. Each has variance $\pi/2$ and a positive probability of being zero. Positive variance excludes a point mass. Every Gaussian with positive variance has a density, so it assigns probability zero to the origin. This is Corollary 1.

The difference persists at every time. The event that all $n$ steps vanish has probability $p_0^n>0$. In fact every position belongs to the same countable additive subgroup, which the Gaussian walk almost surely avoids at all positive integer times. A countable union of Gaussian null events still has probability zero.

## The first 5-adic reference

[Enstad, Jakobsen and Luef, pp. 189–190](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2018.12.004.pdf#page=2) define $\mathbb Z[1/p]$ on p. 189 and identify the dual of $\mathbb Z_p$ on p. 190. For $p=5$, the first group consists of the rational step locations before scaling. The second consists of compatible sequences of residues. The bridge between them is $\widehat{\mathbb Z_5}\simeq\mathbb Z[1/5]/\mathbb Z$. For instance, $7/25$ modulo one labels the character $q\mapsto\exp(2\pi i\,7[q]_{25}/25)$. The [introduction](01_Introduction.tex) cites Enstad, Jakobsen and Luef beside the definition of the group on page 1 and the character formula on page 2. The choice of the step probabilities is specific to this paper.

## One digit at a time

Follow the label $7/25$ in Figure 1 on page 2. It represents a summand of size $7/(25\sigma)$. At frequency $2\pi\sigma$ its phase is $\exp(2\pi i\,7/25)$. At five times that frequency it becomes $\exp(2\pi i\,2/5)$, since $7$ and $2$ have the same residue modulo five. Multiply the frequency by five again and the phase becomes 1.

The label $22/25$ starts at another point. Its difference from $7/25$ is $3/5$, so both points have the same fifth power. Moving probability between them changes the first average while preserving all averages indexed by a multiple of five. This is the elementary calculation behind the nested residue classes.

At a given depth the construction uses a random numerator. We need its residues at different depths to agree. A uniform choice among the five residues $2,7,12,17,22$ modulo 25 has residue 2 modulo 5 with certainty. We can redistribute probability among these five possibilities without changing that fact. This is the freedom we use. A 5-adic integer records all the compatible choices. It is an auxiliary variable. The actual walk takes real steps.

Appendix A shows how to calculate a character average using finite sums. The 20 units modulo 25 give

$$
\frac1{20}\sum_{\substack{0\le u<25\\5\nmid u}}
  \exp(2\pi i\,yu/25)
=\frac{25\,\mathbf 1_{25\mid y}-5\,\mathbf 1_{5\mid y}}{20}.
$$

Subtract the sum over the 5 multiples of 5 from the sum over all 25 residues. The result is $1$ for $y=25$, $-1/4$ for $y=5$ and $0$ for $y=1$. Section 6 uses exactly these three multipliers.

## The choice of five

If a fraction is $m/b^r$, multiplication by $b^g$ makes it integral as soon as $g\ge r$. That explains the alignment of the phases. Two further steps use the digits themselves.

For a sum of two nonzero residues to equal $a$ modulo $b$, its first summand can be anything except $0$ and $a$. There are $b-1$ choices if $a=0$ and $b-2$ otherwise. In binary the only possible pair is $1+1$, which misses the odd class. In Section 5 the parent and its two children also require three different next digits. Both conditions hold as soon as $b\ge3$.

For a prime base the uniform average at a last-digit mismatch is $-1/(b-1)$. The magnitude is $1$ at two and $1/2$ at three. Keeping it at most $1/4$ leaves three quarters of the imaginary displacement available in Section 6. This requires $b\ge5$. As $b$ grows, the nearest nontrivial root of unity moves closer to $1$. Section 9 requires $(1-\cos(2\pi/b))/2>1/4$, hence $b<6$. Only five meets both bounds.

[Appendix A](11_Appendix_5_adic_integers.tex) gives the calculation. [BaseFive.lean](../transparency/formal/BaseFive.lean) proves the finite character formula, the digit counts and the equivalence of the two bounds to $b=5$. It also proves $\mathbb Z[1/q^k]=\mathbb Z[1/q]$ for $q\ge2$ and $k\ge1$. In a block of three binary digits the allowed nonzero residues are $1,\ldots,7$, including $2$. The [companion note](../transparency/Other_bases.md) develops the changes in the analytic estimates. The full Lean construction uses base five.

## The arithmetic in the Fourier sums

The average over the invertible residues modulo $5^s$ is the classical [Ramanujan sum](https://ramanujan.sirinudi.org/Volumes/published/ram21.pdf#page=2) $c_{5^s}([y]_{5^s})$ divided by $4\cdot5^{s-1}$. Equation (A.1) follows by subtracting the multiples of five from the full cyclic sum.

There is also a direct zeta identity. [Section 5](05_Harmonic_equations.tex) sums inverse-square weights over both signs of the integers left after removing multiples of five. The [defining Dirichlet series](https://dlmf.nist.gov/25.2.E1) and the [value at two](https://dlmf.nist.gov/25.6.E1) give

$$
W_* = \sum_{\substack{m\in\mathbb Z\\5\nmid m}}\frac{1}{m^2}
=2(1-5^{-2})\zeta(2)=\frac{8\pi^2}{25}.
$$

More generally, for $\Re s>1$,
$
\sum_{\substack{m\in\mathbb Z\\5\nmid m}} |m|^{-s}
=2\left(\sum_{k\ge1} k^{-s} - \sum_{k\ge1}(5k)^{-s}\right)
=2(1-5^{-s})\zeta(s).
$
In [Euler's product](https://dlmf.nist.gov/25.2.E11), the factor $1-5^{-s}$ removes the prime five. All three series converge absolutely in this half-plane.

At $s=2$ this fixes the initial weight $W_0=W_*/2=4\pi^2/25$ of the first grid. [ZetaWeight.lean](../transparency/formal/ZetaWeight.lean) proves these identities for the actual sum in [SiteWeights.lean](../lean/SiteWeights.lean). The same series bounds the terms away from $q=0$ in Section 3.2 by $8\zeta(2)/(9\pi^2)=4/27$, which keeps the diagonal coefficient positive. [SideWeights.lean](../lean/SideWeights.lean) proves that bound.

In (5.1) the gamma function controls the Fourier coefficients. Its values at $J-2\pi i k/p$ are [nonzero](https://dlmf.nist.gov/5.2#i). Thus the only way to remove the nonconstant Fourier modes in logarithmic time is to force $F_k=0$ for each $k\ne0$. Section 8 chooses the phases in those exponential sums. The Riemann hypothesis concerns the [nontrivial zeros](https://dlmf.nist.gov/25.10#i) of $\zeta(s)$. The construction neither assumes nor determines their location.

## Notation in Sections 2–10

| Symbol | Meaning |
|---|---|
| $X$, $S_n$, $\varphi$ | The variance-one step, its sum at time $n$ and the characteristic function of the step |
| $Y=\sigma X$, $\Psi$ | The unscaled variable on $\Lambda$ and its characteristic function $\Psi(t)=\varphi(\sigma t)$ |
| $x=u+k$, $\nu(u)$ | A value of $Y$, with fractional part $u$ and integer part $k$. The mass of the whole class is $\nu(u)$. |
| $F(v)=\Phi(\sigma v)$, $G_\sigma(v)$ | The central profile and the correction near $\pi/2$ |
| $J$, $\alpha$, $B$ | The power-law exponent, the first divergent absolute moment order and the number of derivatives used in the estimates |
| $q=b^g m$, $b=5$ | A nonzero frequency index with $g\ge0$ and $m$ prime to five. Negative $g$ are auxiliary scales in the Mellin sum. |
| $Z(m)$, $Z_g(m,z)$ | The rate at an interval center and its perturbation at offset $z=v/(2\pi)$ |
| $\ell$, $n_\ell$, $D_\ell$ | Grid level, site count and last character depth. The sample size stays $n$. |

## The cancellation

The formula for $\mathbb E|S_n|$ in (1.2) integrates the $n$th power of the characteristic function against an inverse-square weight after subtracting its real part from one. Only frequencies near modulus one can keep contributing appreciably to the powers at large $n$. The Gaussian has one such region, near zero. The atomic law has infinitely many more.

The obstacle is a small periodic variation in the logarithm of time. At interval centers, extend the sum in Section 4 to all integer scales and write it as $D(t)$. With $\rho=e^{-p}$ and $\rho^J=5^{-2}$, shifting the scale gives $D(e^pt)=e^{-pJ}D(t)$. It follows that $t^JD(t)$ is periodic in $\log t$ with period $p$. A periodic function can vary. The proof needs it to be constant.

Section 5 explains the role of asymmetry. If all rates were real, the required vanishing Fourier coefficients would make a positive atomic measure on the circle equal to a positive multiple of uniform measure. This is impossible. The proof chooses complex conjugate rates. Sections 6–8 realize them with positive probabilities, and Sections 9–10 control the inverse-square weight between the centers.

The proof of Theorem 1 is in **Section 2.3**. Lemma 2.1 evaluates the contribution of the returns. Lemma 2.2 cancels its main term near zero. For the residual sequence $I_n(\Psi_0)$, set $r_n=-\sigma I_n(\Psi_0)/2$. Lemma 2.3 constructs one function whose reflected pair contributes $2r_n/\sigma$ at each $n$. The supports are disjoint, so taking powers introduces no mixed terms. The sum is exactly zero for every $n$.

Equation (2.9) gives the probabilities. It factors out the mass of each residue class before comparing the correction with the positive central term. This works even on classes of arbitrarily small mass. Fourier inversion recovers the intended characteristic function and total mass one.

## Sources for the ideas

1. [Braverman, Mallows and Shepp, Russian original (1995)](https://www.mathnet.ru/eng/tvp3476) and [English edition (1996)](https://doi.org/10.1137/1140027). Page numbers refer to the English edition. Page 238 introduces Klebanov’s question and describes Neupokoeva’s result. On page 240, equation (2.1) treats one variable and (2.3) treats its partial sums. Pages 241–243 give the symmetric characterization and page 245 asks about dropping symmetry.
2. [Il’inskii and Chistyakov, Russian original (1997)](https://www.mathnet.ru/eng/tvp1945) and [English edition (1998)](https://doi.org/10.1137/S0040585X97976246). Theorem 3 gives the uniqueness criterion. Example 1 and Lemma 2 motivate the separated intervals. Example 2 gives a pair of distinct symmetric laws with the same observations for a different target sequence.
3. [Gouvêa, *p-adic Numbers*, third edition](https://link.springer.com/book/10.1007/978-3-030-47295-5). The arithmetic of p-adic integers explains the compatibility of successive residues.
4. [Brillinger (1991), §§2.1–2.2](https://www.stat.berkeley.edu/~brill/Papers/padic.pdf#page=2). A short probability-oriented account of the digits, uniform measure and additive characters.
5. [Taibleson, *Fourier Analysis on Local Fields*](https://press.princeton.edu/books/hardcover/9780691645162/fourier-analysis-on-local-fields). Chapter II, §6 develops Fourier analysis on the ring of integers of a local field. Appendix A gives the finite calculations for this construction.
6. [Flajolet, Gourdon and Dumas (1995)](https://doi.org/10.1016/0304-3975%2895%2900002-E). Mellin transforms of harmonic sums give context for the periodic factor. Section 5 of the article derives the coefficients directly.
7. [Stein and Shakarchi, *Fourier Analysis*](https://press.princeton.edu/books/hardcover/9780691113845/fourier-analysis). Chapter 2 covers Fourier uniqueness and Fejér means. Chapter 5, §3 gives Poisson summation. Equation (9.5) spells out the grid normalization.
8. [Peligrad and Utev (2006)](https://arxiv.org/pdf/math/0510513). Corollary 2 considers mean absolute increments on every subinterval of a continuous time interval. The present observation times are the positive integers.
9. [Esseen and Janson (1985)](https://doi.org/10.1016/0304-4149%2885%2990048-1). The uniform first moment bound on the normalized sums implies finite variance. Section 2.1 then uses the central limit theorem to identify the variance.
10. [Urbanik (1996)](https://doi.org/10.4064/sm-118-2-185-204). The identification problem concerns integrals of a given function against the convolution powers of a law on the nonnegative half-line.
11. [Ramanujan (1918)](https://ramanujan.sirinudi.org/Volumes/published/ram21.pdf#page=2). Equation (2.5) gives the sum over units. Equation (2.7) gives its divisor formula. For a prime power only two terms can survive, yielding (A.1) after normalization.
