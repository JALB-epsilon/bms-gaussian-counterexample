# A non-Gaussian walk with Gaussian mean absolute displacement

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Proof map](docs/ProofMap.md) · [Checked statements](verification/statements.txt) · [Kernel results](verification/RESULTS.md)

Can an asymmetric, purely atomic random walk have the same mean absolute displacement as a standard Gaussian walk at every integer time? The paper constructs a single step law with

$$
\mathbb E|X_1+\cdots+X_n|=\sqrt{2n/\pi}\qquad(n=1,2,\ldots).
$$

**Lean verification is conditional.** Lean proves the central and side lemmas and the implication from the remaining harmonic construction to Theorem 1.1. A second route derives both fixed points from quantitative estimates. The proof of those estimates for a common choice of data is incomplete. The [construction guide](docs/Construction.md) separates the checked steps from the remaining work.

## Read the proof

Start with [the statement](Theorem11.lean), [the remaining hypothesis](Reductions.lean) and [the proof map](docs/ProofMap.md). The [guide to the hypothesis](docs/HarmonicData.md) expands the equations and estimates that a proof must supply.

The quantifiers matter. For every sufficiently large integer $j$, Theorem 1.1 asks for **one** $\sigma>1$ and **one** probability law $\mu$. This $\mu$ must satisfy all six fields of `PaperLaw`.

* It gives total mass one to $\sigma^{-1}\mathbb Z[1/5]$ and assigns positive mass to every point of that group, including zero.
* Reflection about any center changes the law.
* The displayed expectation holds for every positive integer $n$.
* All moments through order $4j+4$ exist and agree with the standard Gaussian moments. The absolute moment of order $4j+5$ is infinite.

Choosing $j$ after a finite moment order has been prescribed gives the strengthening in the abstract. The step law may change with $j$. Multiplication by $\sqrt{\pi/2}$ gives the original normalization $\mathbb E|S_n|=\sqrt n$. The rescaled law has an atom at zero and differs from every real Gaussian, including a point mass.

| Statement in `AbsoluteMoment.Atomic` | What Lean checks |
|---|---|
| [`Theorem11` and `PaperLaw`](Theorem11.lean) | Exact definitions of the target and its six fields |
| [`Central.central_lemma`](CentralConclusion.lean) | Lemma 2.2 for $j\ge 1$ |
| [`Side.side_lemma`](SideLemma.lean) | Lemma 2.3 at any required finite regularity |
| [`HarmonicConstruction.returns`](Reductions.lean) | The harmonic data imply the return estimate and relative mass bounds in Lemma 2.1 |
| [`theorem11_of_band_estimates`](BandConstruction.lean) | The site realizations and the quantitative bounds imply both harmonic systems and the theorem |
| [`theorem11_of_harmonics`](Reductions.lean) | The remaining hypothesis implies Theorem 1.1 |
| [`Theorem11.finite_moments`](Reductions.lean) | How to select one law for any finite moment order |
| [`counterexample_of_harmonics`](Reductions.lean) | The same hypothesis gives the original normalization and excludes every Gaussian |

An axiom report and a theorem statement answer different questions. Lean can verify `H → P` using only the usual foundations even when a proof of `H` is still needed. Read `#check` alongside `#print axioms`.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), Git and Python 3. From the checkout run

```sh
python3 verify.py --cache --fresh
```

The first run downloads the pinned Lean toolchain, dependencies and mathlib cache. Later runs can omit `--cache`. The script builds [`KernelAudit`](KernelAudit.lean), checks the module inventory and transitive axioms, then replays the proofs with Lean's kernel. See [reproduction details and external checks](CHECKS.md) for scope and version pins.

To inspect the statements after building, run

```sh
lake env lean docs/ReadTheorem.lean
```

[Third-party code](THIRD_PARTY.md) includes the attribution and license for the finite-dimensional fixed-point proof.
