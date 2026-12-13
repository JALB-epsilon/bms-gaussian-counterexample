import WalkCorollaries
import CompareWalk

/-!
# The question in the original units

The first result puts an asymmetric law and the entire sequence on one path
space. The second refutes the implication that the sequence of expectations
forces Gaussian increments. Both conclusions use only mathlib notation.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

namespace OriginalQuestion

theorem example_in_original_units :
    ∃ (μ : Measure ℝ) (P : Measure (ℕ → ℝ)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ 0 < μ {0} ∧
      (∀ c : ℝ, μ.map (fun x => 2*c-x) ≠ μ) ∧
      (∀ (m : ℝ) (v : ℝ≥0), μ ≠ gaussianReal m v) ∧
      iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i) P ∧
      (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ => ω i) μ P) ∧
      ∀ n : ℕ, 0 < n →
        Integrable (fun ω => |∑ i ∈ Finset.range n, ω i|) P ∧
        (∫ ω, |∑ i ∈ Finset.range n, ω i| ∂P) = Real.sqrt (n : ℝ) := by
  obtain ⟨ν, ha, hg, hs, allSums⟩ := AbsoluteMoment.Atomic.Walk.original_units
  let μ := (ν : Measure ℝ)
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have hμ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hi : iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ)
      (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hl (i : ℕ) : HasLaw (fun ω : ℕ → ℝ => ω i) μ P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).hasLaw
  refine ⟨μ, P, hμ, inferInstance, ha, hs, hg, hi, hl, ?_⟩
  intro n hn
  simp_rw [Finset.sum_range]
  exact allSums hi hl n hn Fin.val Fin.val_injective

theorem not_forced_gaussian :
    ¬ (∀ (μ : Measure ℝ) (P : Measure (ℕ → ℝ)),
        IsProbabilityMeasure μ → IsProbabilityMeasure P →
        iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i) P →
        (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ => ω i) μ P) →
        (∀ n : ℕ, 0 < n →
          Integrable (fun ω => |∑ i ∈ Finset.range n, ω i|) P ∧
          (∫ ω, |∑ i ∈ Finset.range n, ω i| ∂P) = Real.sqrt (n : ℝ)) →
        ∃ (m : ℝ) (v : ℝ≥0), μ = gaussianReal m v) := by
  intro claimed
  obtain ⟨μ, P, hμ, _, different, hp, hi, hl, hs⟩ := MathlibWalkAudit.check_original
  obtain ⟨m, v, h⟩ := claimed μ P hμ hp hi hl hs
  exact different m v h

#print axioms example_in_original_units
#print axioms not_forced_gaussian

end OriginalQuestion

#check OriginalQuestion.example_in_original_units
#check OriginalQuestion.not_forced_gaussian
