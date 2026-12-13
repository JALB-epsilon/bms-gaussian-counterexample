import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Theorem 1.1 on a single probability space

Only mathlib imports occur here. The random variable is the first coordinate,
indexed by zero. The coordinates give independent repetitions on one path space in
both normalizations. The independence identity is also written out for every
finite set of indices and Borel events.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

def FinalTarget : Prop :=
  ∃ j₀ : ℕ, ∀ j : ℕ, j ≥ j₀ →
   ∃ (σ : ℝ) (μ : Measure ℝ) (P : Measure (ℕ → ℝ)),
    σ > 1 ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧
    iIndepFun (fun i : ℕ => fun x : ℕ → ℝ => x i) P ∧
    (∀ i, P.map (fun x => x i) = μ) ∧
    (∀ (S : Finset ℕ) (A : ℕ → Set ℝ), (∀ i ∈ S, MeasurableSet (A i)) →
      P (⋂ i ∈ S, {x | x i ∈ A i}) = ∏ i ∈ S, μ (A i)) ∧
    (∀ c : ℝ, μ.map (fun x => 2 * c - x) ≠ μ) ∧
    (∀ (a : ℝ) (v : ℝ≥0), μ ≠ gaussianReal a v) ∧
    P {x | ∃ (m : ℤ) (r : ℕ), σ * x 0 = (m : ℝ)/(5 : ℝ)^r} = 1 ∧
    (∀ (m : ℤ) (r : ℕ), 0 < P {x | σ * x 0 = (m : ℝ)/(5 : ℝ)^r}) ∧
    (∀ n : ℕ, n ≥ 1 →
      Integrable (fun x => |∑ i ∈ Finset.range n, x i|) P ∧
      (∫ x, |∑ i ∈ Finset.range n, x i| ∂P) = Real.sqrt (2 * (n : ℝ) / Real.pi) ∧
      Integrable (fun x => |∑ i ∈ Finset.range n, Real.sqrt (Real.pi / 2) * x i|) P ∧
      (∫ x, |∑ i ∈ Finset.range n, Real.sqrt (Real.pi / 2) * x i| ∂P) =
        Real.sqrt (n : ℝ)) ∧
    (∀ k : ℕ, k < 4*j+5 →
      Integrable (fun x => x 0 ^ k) P ∧
      Integrable (fun t : ℝ => t^k) (gaussianReal 0 1) ∧
      (∫ x, x 0 ^ k ∂P) = (∫ t, t^k ∂gaussianReal 0 1)) ∧
    (∫⁻ x, ENNReal.ofReal (|x 0|^(4*j+5)) ∂P) = ⊤
