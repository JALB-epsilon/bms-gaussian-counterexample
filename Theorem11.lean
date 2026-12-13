import AtomicSupport

/-!
# Precise statement of Theorem 1.1

Here the law μ is chosen before the observation time n and before the moment
index k. The first two fields specify the entire set of positive atoms.
The integral of the absolute power at the cutoff takes values in ℝ≥0∞.
The last field records the local reality of the characteristic function
used in the comparison with the uniqueness theorem in the introduction.
Counterexample proves this assertion. PlainStatement expands its terms.
-/

noncomputable section
namespace AbsoluteMoment.Atomic

open MeasureTheory ProbabilityTheory
open scoped ENNReal Real

/-- A finite moment equal to the corresponding Gaussian moment. The use of Integrable
rules out identities obtained from values assigned to divergent integrals. -/
def MomentMatches (μ : ProbabilityMeasure ℝ) (k : ℕ) : Prop :=
  Integrable (fun x : ℝ => x^k) (μ : Measure ℝ) ∧
  (∫ x : ℝ, x^k ∂(μ : Measure ℝ)) = ∫ x : ℝ, x^k ∂gaussianReal 0 1

/-- All claims in the manuscript at fixed j, σ and increment law. -/
structure PaperLaw (j : ℕ) (σ : ℝ) (μ : ProbabilityMeasure ℝ) : Prop where
  concentrated : (μ : Measure ℝ) {x | σ*x ∈ baseFive} = 1
  atoms : ∀ y ∈ baseFive, 0 < (μ : Measure ℝ) {x | σ*x = y}
  asymmetric : ∀ c : ℝ, (μ : Measure ℝ).map (fun x => 2*c-x) ≠ (μ : Measure ℝ)
  readings : ∀ n : ℕ, 0 < n →
    (∫ x : Fin n → ℝ, |∑ i, x i| ∂(ProbabilityMeasure.pi fun _ : Fin n => μ))
       = Real.sqrt (2 * n / Real.pi)
  moments : ∀ k : ℕ, k ≤ 4*j + 4 → MomentMatches μ k
  cutoff : (∫⁻ x : ℝ, ENNReal.ofReal (|x|^(4*j+5)) ∂(μ : Measure ℝ)) = ⊤
  real_near_zero : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
    (charFun (μ : Measure ℝ) t).im = 0

/-- The exact target. The first quantifier is the uniform threshold for j. -/
def Theorem11 : Prop :=
  ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
    ∃ σ : ℝ, 1 < σ ∧ ∃ μ : ProbabilityMeasure ℝ, PaperLaw j σ μ

theorem PaperLaw.atom_zero {j : ℕ} {σ : ℝ} {μ : ProbabilityMeasure ℝ}
    (h : PaperLaw j σ μ) (hσ : 1 < σ) :
    0 < (μ : Measure ℝ) {0} := by
  have hs : σ ≠ 0 := by linarith
  simpa [hs] using h.atoms 0 baseFive.zero_mem

/-- Check directly that the observations use precisely the project definition. -/
theorem PaperLaw.iid {j : ℕ} {σ : ℝ} {μ : ProbabilityMeasure ℝ}
    (h : PaperLaw j σ μ) (n : ℕ) (hn : 0 < n) :
    Prefix.absSumMoment μ n = Real.sqrt (2 * n / Real.pi) :=
  h.readings n hn

/-- Given the paper's assertion, the law in the original units answers
the question with √n and is different from every real Gaussian. -/
theorem PaperLaw.original {j : ℕ} {σ : ℝ} {μ : ProbabilityMeasure ℝ}
    (h : PaperLaw j σ μ) (hσ : 1 < σ) :
    Counterexample (scale μ (√(π / 2))) := by
  have hi : Integrable id (μ : Measure ℝ) := by
    simpa using (h.moments 1 (by omega)).1
  have hp : 0 < √(π / 2) := by positivity
  apply counterexample_of_atom
  · rw [scale_atom μ hp]
    exact h.atom_zero hσ
  · intro n hn
    rw [scale_obs μ hi hp, h.iid n hn, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [Real.pi_ne_zero]

end AbsoluteMoment.Atomic
