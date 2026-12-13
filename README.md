# Gaussian mean absolute displacement from atomic steps

**Jose Antonio Lara Benitez**

Lawrence Berkeley National Laboratory · Department of Statistics, University of California, Berkeley · International Computer Science Institute

**[Read the paper (PDF)](paper/paper.pdf)** · [Introduction](paper/01_Introduction.tex) · [Proof of Theorem 1](paper/02_Step_law.tex) · [References](paper/14_References.tex)

A walk with non-Gaussian steps can have the same mean absolute displacement as a standard Gaussian walk at every positive integer time. For one asymmetric, purely atomic step law,

$$
\mathbb E|X_1+\cdots+X_n|=\sqrt{2n/\pi}\qquad(n\ge1).
$$

The step has variance one and positive mass at zero. Multiplying the steps by $\sqrt{\pi/2}$ gives the original sequence $\sqrt n$. Corollary 1 proves this directly. For each finite moment order we can choose the law to match the standard Gaussian through that order.

## Contents

| Folder | Where to start |
|---|---|
| **[paper](paper/)** | [PDF](paper/paper.pdf), [numbered LaTeX sources](paper/README.md) and [notes on the construction and its sources](paper/Reading_notes.md). |
| **[lean](lean/)** | [Statement in probability notation](lean/PlainStatement.lean), [proof](lean/Counterexample.lean), [section map](lean/docs/ProofMap.md) and [replay results](lean/verification/RESULTS.md). |
| **[transparency](transparency/)** | [Mathematical development](transparency/Development.md), [27 approaches](transparency/Approaches.md), [research inventory](transparency/archive/README.md) and [reproducibility tests](transparency/README.md). |

## Verification

The [Lean conclusion](lean/Counterexample.lean) has no analytic hypotheses. The [harmonic construction](lean/CircleEvidence.lean) proves the premise of the earlier conditional reduction. The stable Lean identifiers `theorem11` and `sqrt_n_walk` correspond to Theorem 1 and Corollary 1.

From the repository root, with [elan](https://github.com/leanprover/elan), Git and Python 3 installed, run

```sh
python3 verify.py --cache --fresh
lake env lean lean/docs/ReadTheorem.lean
python3 transparency/run.py
python3 transparency/formal/check.py
```

The first command builds the pinned Lean sources and checks them in a fresh kernel. The second prints the [theorems and transitive axioms](lean/verification/statements.txt). The last two check the research records and supplementary mathematical statements. The [verification guide](lean/CHECKS.md) describes the scope of the checks, including Lean4Lean, Nanoda, con-ron and con-leche.

The [original question](https://doi.org/10.1137/1140027) concerns arbitrary laws. The example is purely atomic.
