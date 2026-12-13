# From the search to the proof

This is a mathematical account of the research process. It follows the dependencies of the solution. The historical records overlap in time, so this ordering should not be read as an attribution of priority among contributors. The author and the AI systems worked on constructive approaches, uniqueness arguments and adversarial checks. [Provenance](archive/README.md) distinguishes reported contributions from file labels.

## 1. Fix the quantifiers

Professor Philip Ernst brought this problem to the author’s attention in the form $\mathbb E|S_n|=\sqrt n$ for every $n\ge1$. [Corollary 1](../paper/02_Step_law.tex) answers that formulation. The [normalization calculation](../paper/Reading_notes.md#the-two-normalizations) connects it to the earlier published question.

An observer knows $\mathbb E|S_n|$ for every positive integer $n$. Braverman, Mallows and Shepp proved uniqueness for the Gaussian sequence among symmetric laws and asked about dropping symmetry. Compare [the question on page 245](https://repository.upenn.edu/bitstreams/2db3347f-a5cd-4c7e-9fdf-5f46cf963d9c/download#page=8). A purely atomic law is admissible.

The research split into uniqueness tests for special classes and attempts to construct one law. Three early checks separate the problem from easier variants.

* **Wrong order of quantifiers.** A different distribution at each horizon does not settle existence of a single law for all times. Even the sequence of errors $e^{-n}$ is nonzero at every time.
* **Signed solution.** Satisfying the Fourier identities does not guarantee that the inverse transform is a probability. Each mass must be nonnegative, and their sum must be one.
* **Missing information.** Absolute moments of differences and signed logarithmic moments could detect asymmetry. They are extra observations. The original data give sums of independent copies with positive signs.

The [ledger](archive/ledger.tsv) locates examples under rows 14, 120, 175, 179, 198, 214 and 218. The 6 December continuation also studied an explicit renewal model with a fixed atom. Its inverse series contains signs. Obtaining a positive measure with all the renewal identities was a further requirement.

## 2. Use the large frequencies

The Gaussian characteristic function tends to zero. The final law has the opposite behavior along a sequence. For $X=m/(\sigma5^r)$ the phase $e^{2\pi i\sigma 5^g X}$ is one once $g\ge r$. Every fixed atom eventually contributes one. The whole group has no common finite denominator. Thus a dense countable support gives near-returns without a nonzero period.

The older compensation work examined individual returns, phase restrictions and finite windows of Mellin coefficients. The first omitted frequency can invalidate a proposed cancellation. The final proof uses an infinite sequence of finer grids. See the [frequency comparison](../lean/PaperFrequencies.lean) and [grid construction](../lean/docs/GridGuide.md).

## 3. Select all scales at once

At a frequency $5^g m$ with $5\nmid m$, a compound Poisson law gives a factor $\exp(-An\rho^g Z(m))$. The central weight is $5^{-2g}m^{-2}$. Choose $\rho^J=5^{-2}$. Adding auxiliary negative scales turns the scaled sum into a periodic function of log time. A constant positive mean and zero nonconstant harmonics give the desired power law.

For real displacements, the auxiliary harmonic sums would be the Fourier coefficients of a positive atomic measure on the circle. Vanishing at every nonzero frequency would force this measure to be uniform. The construction instead assigns conjugate complex values. The imaginary parts let successively finer grids dominate at the frequencies where a coarser grid stops cancelling.

The probability law on the units must realize those values. Positive products handle the first three levels. At higher levels a fourth-moment bound controls clipping and restoration. The estimates also cover the other integers in each residue class. [Section 8](../lean/docs/IntegerGuide.md) uses Fejér truncations, finite-dimensional fixed points and compactness to obtain one sequence, including its constant term.

## 4. Leave the centers of the intervals

At the interval centers the denominator is an inverse square. Away from the centers the offset changes that weight at every scale. Subtract the solved profile and transform the difference in log time. The resulting equation has a real frequency variable. The same grids permit an inverse based on sampling at $g-r/n_\ell$. The [continuous correction](../lean/docs/ContinuumGuide.md) gives a common analytic disk. The [coefficient estimate](../lean/SectionTen.lean) converts it into a bound proportional to a *single residue's mass*.

## 5. Make the identities exact and the atoms positive

The central profile solves an inverse-level integral equation. Its cusp has order $\alpha=4j+5$. The cusp's sign yields a positive tail proportional to $|x|^{-\alpha-1}$ after inversion. It also cancels the power law to exponentially small error. A single [phase correction](../lean/docs/SideGuide.md) sets all remaining errors to zero. Disjoint supports prevent mixed powers.

Fourier inversion within each coset gives positive masses with the prescribed total. A single integer coset forces divergence of the absolute moment of order $\alpha$. The local expansion determines the lower moments. The proof selects the law after the prescribed moment order and before time varies. See [Theorem 1](../lean/Theorem1.lean), [its proof](../lean/Counterexample.lean) and [the path-space test](formal/FinalTarget.lean).

## 6. Audit the proof and the export

| Checkpoint | Consequence |
|---|---|
| Earlier formal reduction | The reduction now named `theorem1_of_harmonics` requires a witness. A clean axiom report for that implication alone could not prove existence. |
| [CircleEvidence](../lean/CircleEvidence.lean) | `band_inputs` and `harmonic_construction` provide the witness. `theorem1` now has no analytic premise. |
| [Separate statement check](formal/README.md) | A target written with only mathlib imports also requires the literal independent event probabilities and both normalizations on the same paths. |
| [Independent assembly of the power law](formal/FinalPower.lean) | The common radius, positivity, absolute convergence and coefficient conditions hold for the same measure. |
| [Export coverage](../lean/tools/external.py) | A checker can accept a valid prefix of a proof stream. The driver now verifies every requested theorem name and proof record before starting the readers. A truncated export fails this test. |

The archive records reproducible mathematical outcomes. Historic model interactions used different instructions, contexts and compute budgets. The [task set](README.md) offers a common protocol for new comparisons.
