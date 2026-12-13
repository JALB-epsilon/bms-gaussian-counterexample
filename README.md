# A non-Gaussian walk with Gaussian mean absolute displacement

[Paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Main theorem](Counterexample.lean) · [Probability statements](PlainStatement.lean) · [Proof map](docs/ProofMap.md) · [Verification results](verification/RESULTS.md)

An asymmetric random walk can have the Gaussian mean absolute displacement at **every positive integer time**. For independent copies of one purely atomic random variable $X$,

$$
\mathbb E |X_1+\cdots+X_n|=\sqrt{2n/\pi} \qquad (n=1,2,\ldots).
$$

The construction answers the question of [Braverman, Mallows and Shepp](https://doi.org/10.1137/1140027) about dropping symmetry. For every sufficiently large integer $j$, the law agrees with the standard Gaussian through moment $4j+4$ and has infinite absolute moment of order $4j+5$. The choice of $j$ can depend on the number of moments requested. For that choice **one law works for all times**.

## The Lean theorem

[`AbsoluteMoment.Atomic.theorem11`](Counterexample.lean) proves [Theorem 1.1](Theorem11.lean) without any analytic assumptions. Its type has no arguments. The proof constructs the harmonic data in [CircleEvidence.lean](CircleEvidence.lean) and applies the three Fourier estimates in [Reductions.lean](Reductions.lean).

Start with [PlainStatement.lean](PlainStatement.lean) for the precise mathematical conclusions. All three theorem types use Lean core and mathlib alone.

| Theorem in `AbsoluteMoment.Atomic` | Conclusion |
|---|---|
| `gaussian_displacement_counterexample` | Theorem 1.1 in finite product notation. It includes the atoms, asymmetry about every center, moments, divergence, reality near zero and high-frequency returns. |
| `any_finite_moments d` | One law for any prescribed finite moment order $d$ and every time $n\ge1$. |
| `sqrt_n_walk` | One infinite iid process in the original normalization $\mathbb E|S_n|=\sqrt n$. The step law has an atom at zero and differs from every Gaussian, including every point mass. |

The additional statements in [WalkCorollaries.lean](WalkCorollaries.lean) give the exact cutoff for finite absolute moments and allow arbitrary finite selections of distinct iid coordinates. [MathlibWalkStatement.lean](MathlibWalkStatement.lean) declares the three targets using only mathlib imports. [CompareWalk.lean](CompareWalk.lean) applies the proof terms to those targets directly.

For an introduction to the proof, see [the probability interpretation](docs/FoundationsGuide.md), [the construction](docs/Construction.md) and [the correspondence with the paper](docs/ProofMap.md). The law gives full mass to a countable dense subgroup of the line. The absolutely continuous case remains a separate question.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), Git and Python 3. In the checkout run

```sh
python3 verify.py --cache --fresh
lake env lean docs/ReadTheorem.lean
```

The first command builds the pinned sources, checks the public types and transitive axioms, and replays the imported environment in a fresh Lean kernel. Omit `--cache` when the dependencies are already available. The second command prints the [statements and axiom reports](verification/statements.txt).

[CHECKS.md](CHECKS.md) gives the pinned versions and instructions for Lean4Lean, Nanoda, con-ron and con-leche. [THIRD_PARTY.md](THIRD_PARTY.md) records the source and license of the finite-dimensional fixed-point argument.
