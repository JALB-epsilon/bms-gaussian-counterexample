# First absolute moments of partial sums do not characterize the Gaussian law

**[Read the paper](paper.pdf)** · [Reading notes](Reading_notes.md) · [Lean proof](../lean/README.md) · [Research record](../transparency/README.md)

Jose Antonio Lara Benitez

Lawrence Berkeley National Laboratory · Department of Statistics, University of California, Berkeley · International Computer Science Institute

## Reading guide

Page 1 contrasts two experiments that agree on every mean absolute sum. It gives the 1995 question, explains the collaboration behind the answer and cites [Enstad, Jakobsen and Luef, p. 189](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2018.12.004.pdf#page=2) at the definition of $\mathbb Z[1/5]$. Figure 1 on page 2 shows how the atoms indexed by $3/5$, $7/25$ and $22/25$ contribute to the characteristic function. The text then explains the character associated with $7/25$. Page 3 defines Euler's gamma function and uses equation (1.3) to motivate the power law. Appendix A derives the character formulas from finite sums. Its paragraph on the choice of base explains the two numerical bounds that select five. The [supplementary Lean proof](../transparency/formal/BaseFive.lean) checks this calculation.

Page 4 states Theorem 1 and proves Corollary 1 in the $\sqrt n$ normalization. The proof of Theorem 1 starts on that page in Section 2.2. Equation (2.9) gives the probability of each step. Sections 3–10 establish the three estimates used in that proof.

## Editable sources

Compile [paper.tex](paper.tex) in this directory. It contains the title, author block, notation and input order. Each entry below is a separate file.

| File | Contents |
|---|---|
| [00_Abstract.tex](00_Abstract.tex) | Abstract |
| [01_Introduction.tex](01_Introduction.tex) | The 1995 problem, the two experiments and the idea of the proof |
| [02_Step_law.tex](02_Step_law.tex) | Theorem 1, Corollary 1, proof and step probabilities |
| [03_Central_and_side_intervals.tex](03_Central_and_side_intervals.tex) | Central cancellation and side correction |
| [04_Return_frequencies.tex](04_Return_frequencies.tex) | Returns at powers of five |
| [05_Harmonic_equations.tex](05_Harmonic_equations.tex) | The periodic factor and its Fourier coefficients |
| [06_Values_on_the_units.tex](06_Values_on_the_units.tex) | Positive probability laws on the units |
| [07_Fourier_estimates.tex](07_Fourier_estimates.tex) | Bounds for the discrete and continuous equations |
| [08_Integer_harmonics.tex](08_Integer_harmonics.tex) | Simultaneous cancellation at integer frequencies |
| [09_Interval_weights.tex](09_Interval_weights.tex) | Correction across the intervals |
| [10_Fourier_coefficients.tex](10_Fourier_coefficients.tex) | Realizing the correction by its coefficients |
| [11_Appendix_5_adic_integers.tex](11_Appendix_5_adic_integers.tex) | Appendix A on residues and characters |
| [12_Formal_verification.tex](12_Formal_verification.tex) | Lean proof and research record |
| [13_Acknowledgments.tex](13_Acknowledgments.tex) | Acknowledgments and statement on AI use |
| [14_References.tex](14_References.tex) | References and external links |

## Build

From the repository root, use either of the following commands.

```sh
(cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex)
(cd paper && tectonic paper.tex)
```

The TikZ diagram is part of [01_Introduction.tex](01_Introduction.tex). It needs the PGF/TikZ package and uses no external image assets. The bibliography is part of the source. A separate BibTeX run is unnecessary. The [recorded hashes](../lean/verification/PAPER.sha256) identify the released files. TeX versions and build dates may change the PDF bytes on a new build.
