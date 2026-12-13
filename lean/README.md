# The Lean proof

[Read the paper](../paper/paper.pdf) · [Proof map](docs/ProofMap.md) · [Verification guide](CHECKS.md) · [Evidence](verification/RESULTS.md)

The article and the code use the same numbering. In the namespace `AbsoluteMoment.Atomic`, [`theorem1`](Counterexample.lean) proves [Theorem 1](Theorem1.lean), and [`corollary1` and `corollary2`](PlainStatement.lean) prove Corollaries 1 and 2. The proof constructs the harmonic data in [CircleEvidence.lean](CircleEvidence.lean) and applies the Fourier estimates in [Reductions.lean](Reductions.lean).

The [direct answer](../transparency/formal/DirectAnswer.lean) places the asymmetric law and its independent copies on one infinite probability space in the original units. It also proves the logical negation of the proposed characterization.

Start with [PlainStatement.lean](PlainStatement.lean) for the precise mathematical conclusions. All four theorem types use Lean core and mathlib alone.

| Theorem in `AbsoluteMoment.Atomic` | Conclusion |
|---|---|
| `gaussian_displacement_counterexample` | Theorem 1 in finite product notation. It includes the atoms, asymmetry about every center, moments, divergence, reality near zero and high-frequency returns. |
| `any_finite_moments d` | One law for any prescribed finite moment order $d$ and every time $n\ge1$. |
| `corollary1` | One infinite iid process in the original normalization $\mathbb E|S_n|=\sqrt n$. The step law has an atom at zero and differs from every Gaussian, including every point mass. |
| `corollary2` | One law satisfying the identities has a real characteristic function near zero, strict modulus below one at every nonzero frequency and limsup one at infinity. |

The additional statements in [WalkCorollaries.lean](WalkCorollaries.lean) give the exact cutoff for finite absolute moments and allow arbitrary finite selections of distinct iid coordinates. [MathlibWalkStatement.lean](MathlibWalkStatement.lean) declares the four targets using only mathlib imports. [CompareWalk.lean](CompareWalk.lean) checks each proof directly against its target.

The theorem `MathlibWalkAudit.check_theorem1_iff` also proves equivalence in both directions. It preserves the threshold, scale and law. In one direction it deduces the atom at zero, the dense set of atoms, the strict characteristic function bound and the returns. In the other it recovers the compact fields from the same measure.

For an introduction to the proof, see [the probability interpretation](docs/FoundationsGuide.md), [the construction](docs/Construction.md) and [the correspondence with the paper](docs/ProofMap.md). The law gives full mass to a countable dense subgroup of the line. The absolutely continuous case remains a separate question.

## Reproduce the checks from the repository root

Install [elan](https://github.com/leanprover/elan), Git and Python 3. In the checkout run

```sh
python3 verify.py --cache --fresh
lake env lean lean/docs/ReadTheorem.lean
lake env lean lean/docs/TraceTheorem.lean
python3 transparency/formal/check.py --fresh
```

The first command builds the pinned sources, checks the public types and transitive axioms, and replays the imported environment in a fresh Lean kernel. Omit `--cache` when the dependencies are already available. The second command prints the [statements and axiom reports](verification/statements.txt). The third checks the [dependencies used in the proof](verification/dependencies.txt). The fourth checks the [supplementary proofs](../transparency/formal/README.md), including the two sum laws and the value of the first grid weight.

[CHECKS.md](CHECKS.md) gives the pinned versions and instructions for Lean4Lean, Nanoda, con-ron and con-leche. [THIRD_PARTY.md](THIRD_PARTY.md) records the source and license of the finite-dimensional fixed-point argument.

## Reusing the proof

The original Lean and Python sources are available under [Apache-2.0](../LICENSE). The five adapted Brouwer modules retain [their MIT notices](THIRD_PARTY.md). See the [scope of the software license](../README.md#license).
