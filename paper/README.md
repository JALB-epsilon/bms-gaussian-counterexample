# First absolute moments of partial sums do not characterize the Gaussian law

**[Read the paper](paper.pdf)** · [arXiv sources (ZIP)](paper-arxiv.zip) · [Reading notes](Reading_notes.md) · [Lean proof](../lean/README.md) · [Research record](../transparency/README.md)

Jose Antonio Lara Benitez

Lawrence Berkeley National Laboratory · Department of Statistics, University of California, Berkeley · International Computer Science Institute

## Reading guide

A single sum distinguishes the two experiments on page 1 almost surely. Their first absolute moments agree for every sample size. The introduction states the 1995 question and cites [Enstad, Jakobsen and Luef, p. 189](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2018.12.004.pdf#page=2) at the definition of $\mathbb Z[1/5]$. Figure 1 on page 2 shows how the atoms indexed by $3/5$, $7/25$ and $22/25$ contribute to the characteristic function. The text then explains the character associated with $7/25$. Page 3 defines Euler's gamma function and uses equation (1.3) to motivate the power law. Appendix A derives the character formulas from finite sums. Its paragraph on the choice of base explains the two numerical bounds that select five. The [supplementary Lean proof](../transparency/formal/BaseFive.lean) checks this calculation.

Page 4 contains Theorem 1 and both corollaries. Corollary 1 rescales the result to $\sqrt n$. Corollary 2 shows that even for a characteristic function real near zero, a pointwise strict bound at nonzero frequencies cannot replace Cramér’s uniform bound at infinity. Section 2.2 states the three estimates. The proof in Section 2.3 starts on page 7. Equation (2.9) on page 8 gives the individual probabilities. The proof there verifies positivity, normalization, asymmetry and the moment statements. Sections 3–10 establish the estimates.

The [direct answer in the original units](../transparency/formal/DirectAnswer.lean) proves that the identities do not force Gaussianity. The [lemma index](../transparency/formal/NumberedLemmas.lean) connects all eight lemmas with the [recorded Lean statements](../transparency/formal/checked.txt). The [moment check](../transparency/formal/GaussianMoments.lean) proves the numerical formula in part (iii), including the convention at order zero. The [sum-law check](../transparency/formal/SumLaws.lean) proves that every partial sum has an atom at zero. The [central estimate](../transparency/formal/CentralWalk.lean) verifies the order of the loss in the introduction for the same law.

The [Lean proof](../lean/Counterexample.lean) is `theorem1`. The [two corollaries](../lean/PlainStatement.lean) are `corollary1` and `corollary2`. The [equivalence proof](../lean/CompareWalk.lean) compares the compact theorem with a statement using only mathlib imports. The [verification section](12_Formal_verification.tex) links to the tested revision.

The [arithmetic notes](Reading_notes.md#the-arithmetic-in-the-fourier-sums) explain the two uses of $\zeta(2)$. It bounds a sum in Section 3.2 and gives the starting weight of the first grid in Section 5.1. [ZetaWeight.lean](../transparency/formal/ZetaWeight.lean) proves the exact normalization.

## Editable sources

Compile [paper.tex](paper.tex) in this directory. It contains the title, author block, notation and input order. Each entry below is a separate file.

| File | Contents |
|---|---|
| [00_Abstract.tex](00_Abstract.tex) | Abstract |
| [01_Introduction.tex](01_Introduction.tex) | The 1995 problem, the two experiments and the idea of the proof |
| [02_Step_law.tex](02_Step_law.tex) | Theorem 1, both corollaries, the three lemmas and the proof |
| [03_Central_and_side_intervals.tex](03_Central_and_side_intervals.tex) | Central cancellation and side correction |
| [04_Return_frequencies.tex](04_Return_frequencies.tex) | Returns at powers of five |
| [05_Harmonic_equations.tex](05_Harmonic_equations.tex) | The periodic factor, Fourier coefficients and inverse-square weights |
| [06_Values_on_the_units.tex](06_Values_on_the_units.tex) | Positive probability laws on the units |
| [07_Fourier_estimates.tex](07_Fourier_estimates.tex) | Bounds for the discrete and continuous equations |
| [08_Integer_harmonics.tex](08_Integer_harmonics.tex) | Simultaneous cancellation at integer frequencies |
| [09_Interval_weights.tex](09_Interval_weights.tex) | Correction across the intervals |
| [10_Fourier_coefficients.tex](10_Fourier_coefficients.tex) | Realizing the correction by its coefficients |
| [11_Appendix_5_adic_integers.tex](11_Appendix_5_adic_integers.tex) | Appendix A on residues, the choice of five and [the digit calculations in Lean](../transparency/formal/BaseFive.lean) |
| [12_Formal_verification.tex](12_Formal_verification.tex) | Lean proof and research record |
| [13_Acknowledgments.tex](13_Acknowledgments.tex) | Acknowledgments and statement on AI use |
| [14_References.tex](14_References.tex) | References and external links |

## Build

The 29-page PDF was compiled from the 16 TeX files with pdfLaTeX. The first line of [paper.tex](paper.tex) selects PDF output. A conditional selects the XeTeX hyperlink driver under Tectonic. Run the following commands from the repository root. Repeated passes resolve the internal references.

```sh
cd paper
export SOURCE_DATE_EPOCH=1797148800 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
    pdflatex -halt-on-error -interaction=nonstopmode -file-line-error -no-shell-escape paper.tex || exit 1
done
```

The two TikZ diagrams show [phase alignment](01_Introduction.tex) and [nested residue classes](06_Values_on_the_units.tex). The bibliography is part of the source. The [recorded hashes](../lean/verification/PAPER.sha256) identify the released files. The fixed build timestamp removes one source of variation. TeX installations and build directories can still change the PDF bytes. The [arXiv archive](paper-arxiv.zip) contains just the 16 TeX files at its root. Run `python3 -B transparency/run.py` from the repository root to compare each archived source with this directory. The manuscript links to the current sources and pins the Lean proof to [r5](https://github.com/JALB-epsilon/bms-gaussian-counterexample/tree/manuscript-2026-12-13-r5/lean). The Berkeley Lab acknowledgment in r6 leaves the mathematics and Lean files unchanged.

## Publication terms

The [software license](../README.md#license) covers the original Lean and Python code. The paper and its LaTeX sources are outside that grant.
