import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Observations of a walk with iid steps

The expectation is taken on an actual finite product of one probability
law. The original question uses the scale √n. The paper uses variance one.
-/

namespace AbsoluteMoment.Prefix

open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section

abbrev iidProduct (μ : ProbabilityMeasure ℝ) (n : ℕ) :=
  ProbabilityMeasure.pi (fun _ : Fin n => μ)

/-- Expected absolute sum of the coordinates under the iid product law. -/
def absSumMoment (μ : ProbabilityMeasure ℝ) (n : ℕ) : ℝ :=
  ∫ x : Fin n → ℝ, |∑ i, x i| ∂(iidProduct μ n)

private theorem eval_integral (μ : ProbabilityMeasure ℝ) {n : ℕ} (i : Fin n)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (μ : Measure ℝ)) :
    (∫ x : Fin n → ℝ, g (x i) ∂(iidProduct μ n)) = ∫ y, g y ∂(μ : Measure ℝ) := by
  have hp := measurePreserving_eval (fun _ : Fin n => (μ : Measure ℝ)) i
  rw [← hp.map_eq] at hg ⊢
  exact (integral_map hp.measurable.aemeasurable hg).symm

@[simp] theorem absSumMoment_zero (μ : ProbabilityMeasure ℝ) : absSumMoment μ 0 = 0 := by
  simp [absSumMoment]

@[simp] theorem absSumMoment_one (μ : ProbabilityMeasure ℝ) :
    absSumMoment μ 1 = ∫ x, |x| ∂(μ : Measure ℝ) := by
  simpa [absSumMoment, Fin.sum_univ_one] using
    eval_integral μ (0 : Fin 1) (g := abs) (by fun_prop)

end
end AbsoluteMoment.Prefix

namespace AbsoluteMoment

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section

/-- The original square-root observations on the finite iid product spaces. -/
def ExactLaw (μ : ProbabilityMeasure ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → Prefix.absSumMoment μ n = Real.sqrt n

end
end AbsoluteMoment

