# Research approaches

Give one real step law to an observer who knows the sequence of mean absolute sums at every positive integer time. Can the observer tell whether the steps are Gaussian? The historical search tried to prove uniqueness and to build a counterexample. The [paper](../paper/paper.pdf) gives an asymmetric atomic example.

This index preserves the 27 families in the project's 30 November idea map. For orientation, **A10** contains the mechanism that ultimately worked. **A01** supplies the integral identity. **A07**, **A14** and **A16** explain three tests that can be misleading. The later construction and independent checks follow in [Development](Development.md).

Each entry describes the question investigated and its relevance to the final result. Row numbers refer to [the annotated ledger](archive/ledger.tsv). Some rows serve several purposes. The table groups them by one primary subject. The annotations describe research directions and limits of inference. Only the results explicitly connected to the [formal proof](../lean/docs/ProofMap.md) carry the Lean verification reported in this repository.

## Transforms and moments

| ID | Approach and example rows | What it tests and where the argument stops |
|---|---|---|
| A01 | Fourier integral and continuation in time. 120, 204 | Rewrite the observations as weighted integrals of real parts of integer powers. This identity is used in the proof. Extending the exponent to all complex times needs uniqueness and control of the logarithm. The function $\sin(\pi z)$ already illustrates the missing uniqueness condition. |
| A02 | Complex contours. 28, 35, 52, 193, 197–201 | Moving contours can separate large-time contributions if exponential moments exist. The final law has a divergent absolute moment at finite order and has no two-sided exponential moment. |
| A03 | Real inverse branches. 29, 31, 39, 137, 144, 151 | Compare the two real tilts at a common moment-generating-function level. The local inverse branches leave a free displacement. Their analytic hypotheses limit the class reached. |
| A04 | Cumulant equations and variance functions. 17, 27, 126, 132, 190 | Encode the formal identities by a power series. Matching every coefficient would still require a positive law and control of the full Fourier integral. The example matches any chosen finite initial segment. |
| A05 | Zeros and Jensen inequalities. 34, 53, 58, 63, 95–96, 111 | Count zeros with boundary weights. A bound at one level leaves other levels uncontrolled. The method needs a transform domain. |
| A06 | Potential theory and balayage. 18, 101, 195 | Holomorphic moments determine an exterior potential. Distinct interior measures may have the same exterior potential. Realizing a proposed image as a positive step law is another problem. |
| A07 | Moment matrices. 13, 15, 19–20, 148, 192, 203 | Use positive Hankel matrices or a negative pivot to test a candidate. Any fixed number of Gaussian moment constraints is compatible with a non-Gaussian solution by Theorem 1. |

## Return frequencies and probability

| ID | Approach and example rows | What it tests and where the argument stops |
|---|---|---|
| A08 | Wiener–Hopf factorization and ladder heights. 23–24, 61, 64–66, 79–83, 185 | Read crossing and renewal information from the sums. Matching scalar ladder data leaves the problem of realizing compatible ascending and descending factors for one law. |
| A09 | Fixed lattices. 8, 22, 178, 206, 215, 218, 239–240 | A positive lattice span makes the characteristic function periodic up to a phase. The constructed group contains nonzero points arbitrarily close to zero. It has no positive lattice span. |
| A10 | Singular laws and Fourier returns. 33, 42–44, 67–70, 108, 136, 157, 166–169, 198 | Large frequencies where the characteristic function returns near one can balance the integral near zero. The construction prescribes a whole family of returns and removes the error at every time. The [harmonic equations](../lean/docs/HarmonicData.md) record the required data. |
| A11 | Growth from a formal moment hierarchy. 26, 30, 109, 115, 129–133 | Infer a radius of convergence given identities at all orders. The example has only finitely many finite integral moments, for each fixed choice of its order parameter. |
| A12 | Restricted uniqueness. 1, 4, 5, 9, 41, 91, 205, 212 | Ask which extra conditions enforce Gaussianity. The example is asymmetric and keeps a real characteristic function near zero. Its high-frequency modulus has limsup one. |
| A13 | Extremal laws and compactness. 85, 100, 177, 183–184, 219–222 | A limiting construction must retain the readings and a witness of non-Gaussianity. Without such a witness a positive approximate sequence can converge to the Gaussian. |
| A14 | Direct synthesis and finite matching. 14, 114, 123, 170, 214, 220, 227 | A signed inverse transform may meet the equalities. A positive law may meet a finite list. The proof needs positivity and all equalities simultaneously. The residue-by-residue estimates address both requirements. |
| A15 | Subsequences and all-orders expansions | Even a remainder bounded by $e^{-cn}$ is not an exact identity. The [side intervals](../lean/docs/SideGuide.md) remove the entire remaining sequence. |
| A16 | Reflection and mixed sums. 175, 180–181, 233 | A reflected independent copy supplies extra data that detect asymmetry. The observations contain the means for sums with positive signs only. |
| A17 | A signed logarithmic moment. 6, 179 | A companion observable can carry phase information. It is absent from the original question. |
| A18 | Brownian embedding and local time | Translate an absolute moment into an expected local time. Equality of these expectations alone leaves the stopping times and their joint compatibility undetermined. |

## Geometry, comparisons and scope

| ID | Approach and example rows | What it tests and where the argument stops |
|---|---|---|
| A19 | Reciprocal coordinates and interval lengths. 190, 225 | The length of a level interval need not determine its location. A translation in inverse coordinates must also respect the positivity of the transform. |
| A20 | Saddle points and small remainders. 186, 189 | A local expansion does not determine terms smaller than every inverse power. High-frequency regions can contribute separately. |
| A21 | Entropy, Stein identities and transport. 187 | Existing equality cases for stronger statistics do not transfer without a sharp bound from the given absolute moments. |
| A22 | Exponential convexity and positive definiteness. 176, 191–192 | Finite matrices test only finitely many points. The final proof obtains positivity by exhibiting all Fourier coefficients of the desired law. |
| A23 | Normalized convolution blocks. 48, 177, 201, 211 | Replacing a step by a normalized block preserves the readings. Such blocks can approach the Gaussian by the central limit theorem while retaining atoms. |
| A24 | Observation-preserving duality. 180, 223 | Identities relating two non-Gaussian models need a separate argument to hit the prescribed Gaussian sequence. |
| A25 | Transfer from other fields | For each proposed rigidity theorem check its hypotheses on a step law before drawing a conclusion. Several proposed transfers used analyticity, a branch choice, or extra data. |
| A26 | Literature and statement audit. 1 | Distinguish symmetry from general laws, pairs sharing an arbitrary sequence from a specified Gaussian sequence, and integer from continuous time. See [the original article](https://doi.org/10.1137/1140027) and the [later sufficient conditions](https://doi.org/10.1137/S0040585X97976246). |
| A27 | Level paths and boundary integrals. 234–249 | The late contour work studies continuation through a boundary under analytic or regularity hypotheses. It does not supply the unrestricted counterexample. |

## Reading the record

The [archive notes](archive/README.md) explain how the topic labels and source fingerprints were obtained. The older map also listed possibilities for which it could find no completed calculation. Those suggestions are excluded from the list of attempted results. Multiple agents may have contributed to one record, and one agent may have created many records. An entry count does not measure how many independent experiments were run.
