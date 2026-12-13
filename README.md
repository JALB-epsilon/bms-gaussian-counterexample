# First absolute moments of partial sums do not characterize the Gaussian law

**Jose Antonio Lara Benitez**

Lawrence Berkeley National Laboratory · Department of Statistics, University of California, Berkeley · International Computer Science Institute

**[Read the paper (PDF)](paper/paper.pdf)** · [arXiv sources (ZIP)](paper/paper-arxiv.zip) · [Introduction](paper/01_Introduction.tex) · [Proof of Theorem 1](paper/02_Step_law.tex) · [References](paper/14_References.tex)

In 1995 [Braverman, Mallows and Shepp](https://doi.org/10.1137/1140027) proved Gaussian uniqueness under symmetry and asked whether symmetry could be dropped. The paper gives a counterexample. For independent copies of a single asymmetric, purely atomic random variable,

$$
\mathbb E|X_1+\cdots+X_n|=\sqrt{2n/\pi}\qquad(n\ge1).
$$

The summands have mean zero, variance one and positive mass at zero. For every $n$, their sum is supported on a countable group that $N(0,n)$ gives probability zero. We can choose the law to match the standard Gaussian moments through any prescribed finite order. Multiplication by $\sqrt{\pi/2}$ gives the original sequence $\sqrt n$.

The [introduction](paper/01_Introduction.tex) explains how residues modulo powers of five control the high frequencies. In the [PDF](paper/paper.pdf), page 4 states Theorem 1 and proves both corollaries. Section 2.2 gives the three estimates. The [proof of Theorem 1](paper/02_Step_law.tex) starts in Section 2.3 on page 7. On page 8, equation (2.9) gives the probability of each atom. The rest of the proof verifies positivity and normalization.

## Contents

| Folder | Where to start |
|---|---|
| **[paper](paper/)** | [PDF](paper/paper.pdf), [numbered LaTeX sources](paper/README.md) and [notes on the construction and its sources](paper/Reading_notes.md). |
| **[lean](lean/)** | [Statement in probability notation](lean/PlainStatement.lean), [proof](lean/Counterexample.lean), [section map](lean/docs/ProofMap.md) and [replay results](lean/verification/RESULTS.md). |
| **[transparency](transparency/)** | [Mathematical development](transparency/Development.md), [27 approaches](transparency/Approaches.md), [research inventory](transparency/archive/README.md) and [reproducibility tests](transparency/README.md). |

## Verification

[Direct answer to the original problem](transparency/formal/DirectAnswer.lean) gives one infinite iid sequence in the original units. The proof of `OriginalQuestion.example_in_original_units` gives an asymmetric law with positive mass at zero. The theorem `OriginalQuestion.not_forced_gaussian` negates the proposed implication. Both statements include integrability for every prefix.

The [eight numbered lemmas](transparency/formal/README.md#the-eight-numbered-lemmas) have a [Lean index](transparency/formal/NumberedLemmas.lean) and a [replay transcript](transparency/formal/checked.txt). The [proof map](lean/docs/ProofMap.md) identifies which estimates feed the theorem and where the paper uses a different bound.

[Theorem 1](lean/Theorem1.lean) has the unconditional proof [`theorem1`](lean/Counterexample.lean). It applies the reduction to the [proved harmonic construction](lean/CircleEvidence.lean). [Corollaries 1 and 2](lean/PlainStatement.lean) give the $\sqrt n$ formulation and the sharpness of the high-frequency condition, respectively. The [dependency trace](lean/verification/dependencies.txt) identifies the intermediate results used in Sections 2–10.

[CompareWalk.lean](lean/CompareWalk.lean) proves that the compact theorem and its [expanded probability statement](lean/MathlibWalkStatement.lean) imply each other. The proof keeps the same law and scale in both directions. [Supplementary checks](transparency/formal/README.md) cover the two normalizations on one path space, the singularity of the sum laws, the central asymptotics, the power law, the choice of base and the inverse-square sum in Section 5.

From the repository root, with [elan](https://github.com/leanprover/elan), Git and Python 3 installed, run

```sh
python3 verify.py --cache --fresh
lake env lean lean/docs/ReadTheorem.lean
lake env lean lean/docs/TraceTheorem.lean
python3 transparency/run.py
python3 transparency/formal/check.py --fresh
```

The first command builds the pinned Lean sources and checks them in a fresh kernel. The second prints the [theorems and transitive axioms](lean/verification/statements.txt). The third traces selected dependencies of the theorem and its corollaries. The last two check the research records and supplementary mathematical statements. The [verification guide](lean/CHECKS.md) describes the scope of the checks, including Lean4Lean, Nanoda, con-ron and con-leche.

The [reading notes](paper/Reading_notes.md) explain how the choice of five enters the proof. [BaseFive.lean](transparency/formal/BaseFive.lean) proves the digit counts, the character formula and the two inequalities that select five. The full Lean counterexample uses base five. A separate [mathematical note](transparency/Other_bases.md) treats other primes.

The [original question](https://doi.org/10.1137/1140027) concerns arbitrary laws. The example is purely atomic.

## License

The original Lean and Python source files in this repository are licensed under the [Apache License, Version 2.0](LICENSE). You may reuse and adapt the proof and the verification tools under those terms.

The five modules adapted from harfe’s Brouwer formalization retain their [MIT license and copyright notice](lean/THIRD_PARTY.md). Each of those files includes the notice.

The software license excludes the paper, its LaTeX sources, the research notes and the archival material.
