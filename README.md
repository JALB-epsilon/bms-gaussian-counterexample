# First absolute moments of partial sums do not characterize the Gaussian law

**Jose Antonio Lara Benitez**

Lawrence Berkeley National Laboratory · Department of Statistics, University of California, Berkeley · International Computer Science Institute

**[Read the paper (PDF)](paper/paper.pdf)** · [Introduction](paper/01_Introduction.tex) · [Proof of Theorem 1](paper/02_Step_law.tex) · [References](paper/14_References.tex)

In 1995 [Braverman, Mallows and Shepp](https://doi.org/10.1137/1140027) proved Gaussian uniqueness under symmetry and asked whether symmetry could be dropped. The paper gives a counterexample. For independent copies of a single asymmetric, purely atomic random variable,

$$
\mathbb E|X_1+\cdots+X_n|=\sqrt{2n/\pi}\qquad(n\ge1).
$$

Each summand has variance one and positive mass at zero. Multiplying the summands by $\sqrt{\pi/2}$ gives the original sequence $\sqrt n$. For any prescribed finite order we can also match the standard Gaussian moments through that order.

The [introduction](paper/01_Introduction.tex) explains the two experiments and the arithmetic of the atoms. Theorem 1, Corollary 1 and the start of the [proof](paper/02_Step_law.tex) appear on page 4. Equation (2.9) gives the individual masses.

## Contents

| Folder | Where to start |
|---|---|
| **[paper](paper/)** | [PDF](paper/paper.pdf), [numbered LaTeX sources](paper/README.md) and [notes on the construction and its sources](paper/Reading_notes.md). |
| **[lean](lean/)** | [Statement in probability notation](lean/PlainStatement.lean), [proof](lean/Counterexample.lean), [section map](lean/docs/ProofMap.md) and [replay results](lean/verification/RESULTS.md). |
| **[transparency](transparency/)** | [Mathematical development](transparency/Development.md), [27 approaches](transparency/Approaches.md), [research inventory](transparency/archive/README.md) and [reproducibility tests](transparency/README.md). |

## Verification

[Theorem 1](lean/Theorem1.lean) is proved by [`theorem1`](lean/Counterexample.lean). It applies the reduction to the [proved harmonic construction](lean/CircleEvidence.lean). [Corollary 1](lean/PlainStatement.lean) is `corollary1`. Both proofs are unconditional.

[CompareWalk.lean](lean/CompareWalk.lean) proves that the compact theorem and its [expanded probability statement](lean/MathlibWalkStatement.lean) imply each other. The proof keeps the same law and scale in both directions. [Supplementary checks](transparency/formal/README.md) cover the two normalizations on one path space, the singularity of the sum laws, the central asymptotics, the power law, the choice of base and the inverse-square sum in Section 5.

From the repository root, with [elan](https://github.com/leanprover/elan), Git and Python 3 installed, run

```sh
python3 verify.py --cache --fresh
lake env lean lean/docs/ReadTheorem.lean
python3 transparency/run.py
python3 transparency/formal/check.py
```

The first command builds the pinned Lean sources and checks them in a fresh kernel. The second prints the [theorems and transitive axioms](lean/verification/statements.txt). The last two check the research records and supplementary mathematical statements. The [verification guide](lean/CHECKS.md) describes the scope of the checks, including Lean4Lean, Nanoda, con-ron and con-leche.

The [reading notes](paper/Reading_notes.md) explain the choice of five and the Ramanujan sum. A separate [mathematical note](transparency/Other_bases.md) treats other primes. The Lean theorem fixes the atom grid at base five.

The [original question](https://doi.org/10.1137/1140027) concerns arbitrary laws. The example is purely atomic.
