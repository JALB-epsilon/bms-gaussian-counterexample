import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Main propositions in a mathlib-only environment

This module imports no project declarations. The separate comparison file
asks Lean to inhabit these propositions using the public proof terms.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace MathlibWalkAudit

/-- The original characterization problem on the canonical path space. -/
def Original : Prop :=
    ∃ (μ : Measure ℝ) (P : Measure (ℕ → ℝ)),
      IsProbabilityMeasure μ ∧ 0 < μ {0} ∧
      (∀ (m : ℝ) (v : ℝ≥0), μ ≠ gaussianReal m v) ∧
      IsProbabilityMeasure P ∧
      iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i) P ∧
      (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ => ω i) μ P) ∧
      ∀ n : ℕ, 0 < n →
        Integrable (fun ω => |∑ i ∈ Finset.range n, ω i|) P ∧
        (∫ ω, |∑ i ∈ Finset.range n, ω i| ∂P) = Real.sqrt (n : ℝ)

/-- The high-frequency conclusion in Corollary 2, for one law at all times.
The filter comap abs atTop means that the absolute value tends to infinity. -/
def Sharpness : Prop :=
    ∃ (σ : ℝ) (μ : Measure ℝ), 1 < σ ∧ IsProbabilityMeasure μ ∧
      0 < μ {0} ∧ (∀ c : ℝ, μ.map (fun x : ℝ => 2*c-x) ≠ μ) ∧
      (∀ (m : ℝ) (v : ℝ≥0), μ ≠ gaussianReal m v) ∧
      (∀ n : ℕ, 0 < n →
        Integrable (fun x : Fin n → ℝ => |∑ i : Fin n, x i|) (Measure.pi (fun _ : Fin n => μ)) ∧
        (∫ x : Fin n → ℝ, |∑ i : Fin n, x i| ∂Measure.pi (fun _ : Fin n => μ)) =
          Real.sqrt (2*(n : ℝ)/Real.pi)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → (charFun μ t).im = 0) ∧
      (∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ < 1) ∧
      Filter.Tendsto (fun g : ℕ => charFun μ (2*Real.pi*σ*(5:ℝ)^g))
        Filter.atTop (nhds 1) ∧
      Filter.limsup (fun t : ℝ => ‖charFun μ t‖)
        (Filter.comap (fun t : ℝ => |t|) Filter.atTop) = 1

/-- The order d can be fixed before any law is chosen. -/
def FiniteOrder (d : ℕ) : Prop :=
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ 0 < μ {0} ∧
      (∀ c : ℝ, μ.map (fun x : ℝ => 2*c-x) ≠ μ) ∧
      (∀ (m : ℝ) (v : ℝ≥0), μ ≠ gaussianReal m v) ∧
      (∀ k : ℕ, k ≤ d → Integrable (fun x : ℝ => x^k) μ ∧
        (∫ x : ℝ, x^k ∂μ) = ∫ x : ℝ, x^k ∂gaussianReal 0 1) ∧
      ∀ n : ℕ, 0 < n →
        Integrable (fun x : Fin n → ℝ => |∑ i : Fin n, x i|)
          (Measure.pi (fun _ : Fin n => μ)) ∧
        (∫ x : Fin n → ℝ, |∑ i : Fin n, x i| ∂Measure.pi (fun _ : Fin n => μ)) =
          Real.sqrt (2*(n : ℝ)/Real.pi)

/-- Theorem 1 and its frequency consequences. -/
def Statement : Prop :=
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∃ (σ : ℝ) (μ : Measure ℝ),
      1 < σ ∧ IsProbabilityMeasure μ ∧
      μ {x | ∃ (r : ℕ) (m : ℤ), (5:ℝ)^r * (σ*x) = (m : ℝ)} = 1 ∧
      (∀ x : ℝ, 0 < μ {x} ↔ ∃ (r : ℕ) (m : ℤ), (5:ℝ)^r * (σ*x) = (m : ℝ)) ∧
      0 < μ {0} ∧ Dense {x : ℝ | 0 < μ {x}} ∧
      (∀ c : ℝ, μ.map (fun x : ℝ => 2*c-x) ≠ μ) ∧
      (∀ (m : ℝ) (v : ℝ≥0), μ ≠ gaussianReal m v) ∧
      (∫ x : ℝ, x ∂μ) = 0 ∧ (∫ x : ℝ, x^2 ∂μ) = 1 ∧
      (∀ n : ℕ, 0 < n →
        Integrable (fun x : Fin n → ℝ => |∑ i : Fin n, x i|)
          (Measure.pi (fun _ : Fin n => μ)) ∧
        (∫ x : Fin n → ℝ, |∑ i : Fin n, x i| ∂Measure.pi (fun _ : Fin n => μ)) =
          Real.sqrt (2*(n : ℝ)/Real.pi)) ∧
      (∀ k : ℕ, k ≤ 4*j+4 →
        Integrable (fun x : ℝ => x^k) μ ∧
        Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) ∧
        (∫ x : ℝ, x^k ∂μ) = ∫ x : ℝ, x^k ∂gaussianReal 0 1) ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (|x|^(4*j+5)) ∂μ) = ⊤ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → (charFun μ t).im = 0) ∧
      (∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ < 1) ∧
      Filter.Tendsto (fun g : ℕ => 2*Real.pi*σ*(5:ℝ)^g) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun g : ℕ => charFun μ (2*Real.pi*σ*(5:ℝ)^g))
        Filter.atTop (nhds 1)

end MathlibWalkAudit
