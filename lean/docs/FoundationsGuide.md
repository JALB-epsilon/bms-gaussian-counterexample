# From a Lean proof to a random walk

The theorem `AbsoluteMoment.Atomic.theorem1` in [Counterexample.lean](../Counterexample.lean) has no hypotheses. Start with [PlainStatement.lean](../PlainStatement.lean) to read its conclusions in the notation of mathlib. The four public statements concern the same mathematical problem. [CompareWalk.lean](../CompareWalk.lean) proves the equivalence of the compact and expanded statements of Theorem 1.

| Theorem | Result |
|---|---|
| `gaussian_displacement_counterexample` | Theorem 1, the normalized mean and variance, the full set of atoms and the characteristic function assertions |
| `any_finite_moments d` | A law chosen after any prescribed finite moment order $d$, with all positive-integer readings |
| `corollary1` | One infinite iid walk with a non-Gaussian increment law and $\mathbb E|S_n|=\sqrt n$ |
| `corollary2` | One asymmetric law with all the observations, local reality, strict modulus below one away from zero, and limsup one at infinity |

[Corollary 2](../PaperFrequencies.lean) uses the filter `comap (fun t : ℝ => |t|) atTop`. This is the two-sided limit $|t|\to\infty$. The sequence $2\pi\sigma 5^g$ tends to infinity and yields a lower bound of one on the limsup. The characteristic function bound supplies the reverse inequality. The frequencies and the observations refer to one probability measure.

## Order of the choices

[Theorem1.lean](../Theorem1.lean) defines the proposition
$$
 \exists j_0\in\mathbb N\quad
 \forall j\in\mathbb N,\ j\ge j_0\quad
 \exists \sigma>1\quad
 \exists \mu\in\mathcal P(\mathbb R)\quad
 \mathrm{PaperLaw}(j,\sigma,\mu).
$$
This is the manuscript's quantifier “for every sufficiently large integer $j$.” The threshold itself is admissible. In the proof, a large dyadic $N$ is chosen before $j$. The bound $j\ge N^{200}$ ensures $J=2j+1/2\ge N^{200}$. The central construction also requires $j\ge1$. A common threshold includes both requirements.

All fields of `PaperLaw` apply to this one $\mu$. In particular the quantifiers over $n$ and $k$ occur inside the law's properties. A reader who prescribes $d$ first may take $j=j_0+d$. Different choices of $j$ can give different laws.

## The seven assertions

1. `concentrated` says $\mu\{x:\sigma x\in\mathbb Z[1/5]\}=1$.
2. `atoms` makes every point of that grid a positive atom. In [AtomicSupport.lean](../AtomicSupport.lean), `baseFive` is the set of $x$ with $5^r x=m$ for some $r\in\mathbb N$, $m\in\mathbb Z$. It is countable. As $\sigma>1$, each equality $\sigma x=y$ singles out $x=y/\sigma$. The first two fields therefore specify a purely atomic law. The theorem `PaperLaw.positive_iff` in [PaperFrequencies.lean](../PaperFrequencies.lean) gives the equivalence for individual points.
3. `asymmetric` excludes invariance under $x\mapsto 2c-x$ for every real $c$.
4. `readings` integrates the absolute sum of the $n$ coordinates against the product of $n$ copies of $\mu$. Its target is $\sqrt{2n/\pi}$ for every $n>0$.
5. `moments` requires `MomentMatches μ k` for $0\le k\le4j+4$. This includes integrability of $x^k$ and equality to the moment of `gaussianReal 0 1`. The second parameter in this mathlib distribution is the variance. The theorem `PaperLaw.first_two` gives mean zero and second moment one.
6. `cutoff` uses the extended nonnegative integral of $|x|^{4j+5}$ and sets it equal to $+\infty$. The result `PaperLaw.not_integrable_cutoff` rules out ordinary integrability at this order.
7. `real_near_zero` gives an $\varepsilon>0$ on which $\operatorname{Im}\varphi(t)=0$ whenever $|t|<\varepsilon$. This is an additional claim in the introduction. [PaperConstruction.lean](../PaperConstruction.lean) derives it from `AtomicLaw.central_germ`, which identifies $\varphi$ with the real central profile there.

[PaperFrequencies.lean](../PaperFrequencies.lean) proves density of the atoms, $|\varphi(t)|<1$ for $t\ne0$, and $\varphi(2\pi\sigma5^g)\to1$. Density of the grid and countability of the grid are compatible.

## Integrability and the infinite process

A real-valued Bochner integral in Lean is assigned zero when integrability fails. Three checks in [WalkStatement.lean](../WalkStatement.lean) handle this convention.

* `sum_integrable_of_positive` deduces integrability from the positive value of the reading for $n>0$. [PlainStatement.lean](../PlainStatement.lean) includes integrability explicitly.
* `gaussian_power_integrable` proves finiteness of every comparison moment from the Gaussian exponential moment. Integrability on the constructed law is part of `MomentMatches`.
* The divergent moment is a nonnegative integral in $[0,\infty]$. Its value is infinite.

For any iid family $X_i$ with law $\mu$, `iid_prefix_integral` identifies the joint law of $(X_0,\dots,X_{n-1})$ with `Measure.pi (fun _ : Fin n => μ)`. It applies the map formula for integration to the absolute coordinate sum. The theorem `PaperLaw.walk_on` then gives the same reading on every probability space realizing such a family.

The theorem `iid_coordinates` provides the family itself on $\mathbb R^{\mathbb N}$ with the infinite product measure `Measure.infinitePi`. Independence is mathlib's `iIndepFun` and each marginal assertion is `HasLaw`. The theorem `Theorem1.walks` retains all the quantifiers over $j$ and realizes every time $n$ on the same space. The indices start at zero, so `Finset.range n` has exactly $n$ terms.

## Normalization and non-Gaussianity

[AtomicAssembly.lean](../AtomicAssembly.lean) defines `scale μ b` as the image under multiplication by $b$. For $b=\sqrt{\pi/2}$, the reading becomes
$$
 \sqrt{\pi/2}\sqrt{2n/\pi}=\sqrt n .
$$
The atom at zero persists under this scaling. A Gaussian of positive variance assigns mass zero to a singleton. A Gaussian of zero variance with an atom at the origin is the point mass at zero, whose time-one reading is zero. Thus `Counterexample` excludes every real Gaussian including the degenerate case. Theorem `corollary1` expresses this conclusion with ordinary measures on $\mathbb R$ and $\mathbb R^{\mathbb N}$.

## Construction and assumptions

[AtomicAssembly.lean](../AtomicAssembly.lean) defines the Fourier defect, the side integral, and the operation `glue` adding the side and its conjugate reflection. The predicate `Separated` requires pairwise disjoint nonzero sets. It permits taking powers separately for each positive integer. The objects `Rows` contain the actual Fourier coefficients, positive leading terms, relative error bounds and an integrable majorant. The definition `massMeasure` sums weighted Dirac measures. At frequency zero the coefficient expansion gives total mass one. The relative bounds imply strictly positive coefficients.

[AtomicSupport.lean](../AtomicSupport.lean) uses `FiveResidue` for representatives of $\mathbb Z[1/5]$ in $[0,1)$. The map `loc fiveRep` adds an integer to a representative. Its injectivity and range establish that this is a parametrization of the whole group. `LawPair` retains the rescaling relation between the paper's law and the law in the original units. `Returns` records the characteristic function limit and the failure of a strict uniform bound at large frequencies.

[Reductions.lean](../Reductions.lean) and [BandConstruction.lean](../BandConstruction.lean) supply conditional steps in the proof. The required harmonic data and band estimates are established in [CircleEvidence.lean](../CircleEvidence.lean). The final declaration in [Counterexample.lean](../Counterexample.lean) applies the reduction to those data. [PlainStatement.lean](../PlainStatement.lean) then expands the result using mathlib types exclusively.

## Reading the proof checks

The four public theorem statements also pass a separate type comparison. They were elaborated in [a module importing only mathlib](../MathlibWalkStatement.lean), before importing any project definitions, notation or instances. The proof terms from [PlainStatement.lean](../PlainStatement.lean) inhabit the four independently elaborated propositions directly in [CompareWalk.lean](../CompareWalk.lean). This checks that the probability statements have their ordinary mathlib meaning.

The transitive axiom reports for these proofs contain `propext`, `Classical.choice` and `Quot.sound`. The project uses classical existence arguments. The proof establishes existence without supplying a numerical list of the masses. The kernel checks the formal statements and proofs. The correspondence of those statements to the paper is the subject of this guide.
