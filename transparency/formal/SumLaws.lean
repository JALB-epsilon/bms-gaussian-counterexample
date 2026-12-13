import PlainStatement

/-!
# The laws of the partial sums in Theorem 1

The all-zero vector supplies an atom at zero. Addition preserves the
rescaled countable group. Each sum therefore gives full mass to a set
of Gaussian measure zero, even though the first absolute moments agree.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Real NNReal

noncomputable section
namespace AbsoluteMoment.Atomic

variable {j : ℕ} {σ : ℝ} {μ : ProbabilityMeasure ℝ}

/-- Push forward the finite iid product used in Theorem 1 by addition. -/
def sumLaw (μ : ProbabilityMeasure ℝ) (n : ℕ) : Measure ℝ :=
  (Prefix.iidProduct μ n : Measure (Fin n → ℝ)).map (fun x => ∑ i, x i)

private lemma scaled_grid_countable (hσ : 1 < σ) :
    {x : ℝ | σ*x ∈ baseFive}.Countable :=
  countable_baseFive.preimage (mul_right_injective₀ (by linarith : σ ≠ 0))

/-- The all-zero vector has mass p₀ⁿ and its sum is zero. -/
theorem PaperLaw.sum_atom_zero (h : PaperLaw j σ μ) (hσ : 1 < σ) (n : ℕ) :
    0 < (μ : Measure ℝ) {0} ^ n ∧
    (μ : Measure ℝ) {0} ^ n ≤ sumLaw μ n {0} := by
  refine ⟨pos_iff_ne_zero.mpr (pow_ne_zero n (h.atom_zero hσ).ne'), ?_⟩
  rw [sumLaw, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  calc
    _ = Measure.pi (fun _ : Fin n => (μ : Measure ℝ)) {(0 : Fin n → ℝ)} := by
      rw [Measure.pi_singleton]
      simp
    _ ≤ _ := measure_mono (singleton_subset_iff.mpr (by simp))

/-- Every coordinate belongs to the group almost surely, hence so does the sum. -/
theorem PaperLaw.sum_concentrated (h : PaperLaw j σ μ) (hσ : 1 < σ) (n : ℕ) :
    sumLaw μ n {x | σ*x ∈ baseFive} = 1 := by
  rw [sumLaw, Measure.map_apply (by fun_prop) (scaled_grid_countable hσ).measurableSet]
  apply le_antisymm prob_le_one
  calc
    _ = Measure.pi (fun _ : Fin n => (μ : Measure ℝ))
        (Set.pi univ (fun _ => {x | σ*x ∈ baseFive})) := by
      rw [Measure.pi_pi]
      simp [h.concentrated]
    _ ≤ _ := by
      apply measure_mono
      intro x hx
      change σ * ∑ i, x i ∈ baseFive
      rw [Finset.mul_sum]
      exact baseFive.sum_mem (fun i _ => hx i (mem_univ _))

/-- For positive n the Gaussian of variance n gives zero mass to the group. -/
theorem PaperLaw.sum_mutuallySingular (h : PaperLaw j σ μ) (hσ : 1 < σ)
    (n : ℕ) (hn : 0 < n) : sumLaw μ n ⟂ₘ gaussianReal 0 (n : ℝ≥0) := by
  have hc := scaled_grid_countable hσ
  have hv : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  haveI : IsProbabilityMeasure (sumLaw μ n) := by
    unfold sumLaw
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  exact Measure.MutuallySingular.symm ⟨_, hc.measurableSet,
    gaussianReal_absolutelyContinuous 0 hv (hc.measure_zero volume),
    (prob_compl_eq_zero_iff hc.measurableSet).mpr (h.sum_concentrated hσ n)⟩

/-- One law for each sufficiently large j realizes all the conclusions at every time. -/
theorem theorem1_sum_laws :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∃ (σ : ℝ) (μ : ProbabilityMeasure ℝ), 1 < σ ∧ PaperLaw j σ μ ∧
        {x : ℝ | σ*x ∈ baseFive}.Countable ∧
        ∀ n : ℕ, 0 < n →
          0 < (μ : Measure ℝ) {0} ^ n ∧
          (μ : Measure ℝ) {0} ^ n ≤ sumLaw μ n {0} ∧
          sumLaw μ n {x | σ*x ∈ baseFive} = 1 ∧
          sumLaw μ n ⟂ₘ gaussianReal 0 (n : ℝ≥0) ∧
          (∫ y, |y| ∂sumLaw μ n) = √(2*n/π) := by
  obtain ⟨j₀,hj⟩ := theorem1
  refine ⟨j₀, fun j hj₀ => ?_⟩
  obtain ⟨σ,hσ,μ,h⟩ := hj j hj₀
  refine ⟨σ,μ,hσ,h,scaled_grid_countable hσ,fun n hn => ?_⟩
  obtain ⟨hp,hbound⟩ := h.sum_atom_zero hσ n
  refine ⟨hp,hbound,h.sum_concentrated hσ n,h.sum_mutuallySingular hσ n hn,?_⟩
  rw [sumLaw, integral_map (by fun_prop) (by fun_prop)]
  exact h.readings n hn

#print axioms PaperLaw.sum_atom_zero
#print axioms PaperLaw.sum_concentrated
#print axioms PaperLaw.sum_mutuallySingular
#print axioms theorem1_sum_laws

end AbsoluteMoment.Atomic
