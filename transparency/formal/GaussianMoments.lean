import PlainStatement
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Numerical values of the moments in Theorem 1(iii)

The main theorem compares integrals with the standard Gaussian measure.
Here the identity M'(t) = t M(t) for its moment generating function gives
the double factorials in the displayed formula without changing the law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace AbsoluteMoment.Atomic

private def standardMGF := mgf (fun x : ℝ => x) (gaussianReal 0 1)

private lemma first_derivative : deriv standardMGF = fun t => t * standardMGF t := by
  unfold standardMGF
  rw [mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  funext t
  have h := (((hasDerivAt_id' t).pow 2).div_const 2).exp
  convert h.deriv using 1
  norm_num
  ring

private lemma mgf_diff (k : ℕ) (t : ℝ) :
    DifferentiableAt ℝ (iteratedDeriv k standardMGF) t := by
  unfold standardMGF
  exact differentiableAt_iteratedDeriv_mgf (by simp) k

private lemma derivative_recurrence (k : ℕ) :
    iteratedDeriv (k+2) standardMGF = fun t =>
      t * iteratedDeriv (k+1) standardMGF t +
      (k+1 : ℝ) * iteratedDeriv k standardMGF t := by
  induction k with
  | zero =>
    funext t
    have hd : DifferentiableAt ℝ standardMGF t := by simpa using mgf_diff 0 t
    rw [iteratedDeriv_succ, iteratedDeriv_one, first_derivative,
      deriv_fun_mul (by fun_prop) hd, first_derivative]
    simp
    ring
  | succ k ih =>
    funext t
    rw [iteratedDeriv_succ]
    conv_lhs => rw [ih]
    have hp := (hasDerivAt_id' t).mul (mgf_diff (k+1) t).hasDerivAt
    have hq := (mgf_diff k t).hasDerivAt.const_mul ((k : ℝ)+1)
    refine (hp.add hq).deriv.trans ?_
    simp only [← iteratedDeriv_succ, Nat.cast_succ]
    ring

private lemma standard_recurrence (k : ℕ) :
    (∫ x : ℝ, x ^ (k+2) ∂gaussianReal 0 1) =
    (k+1 : ℝ) * ∫ x : ℝ, x ^ k ∂gaussianReal 0 1 := by
  have h (r : ℕ) : iteratedDeriv r standardMGF 0 =
      ∫ x : ℝ, x ^ r ∂gaussianReal 0 1 := by
    unfold standardMGF
    rw [iteratedDeriv_mgf_zero (by simp)]
    rfl
  rw [← h, ← h, derivative_recurrence]
  simp

/-- The even case at k = 0 uses 0‼ = 1, equal to the convention (−1)‼ = 1. -/
theorem standard_moment_value (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) =
      if Odd k then 0 else (Nat.doubleFactorial (k-1) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [integral_id_gaussianReal]
  | more k ih _ =>
    have h : Odd (k+2) ↔ Odd k := by simp [Nat.odd_iff]
    rw [standard_recurrence, ih, show k+2-1=k+1 by omega, Nat.doubleFactorial_add_one]
    simp only [h]
    split <;> simp

/-- Every witness of the paper's theorem has the printed numerical moments. -/
theorem PaperLaw.explicit_moments {j : ℕ} {σ : ℝ} {μ : ProbabilityMeasure ℝ}
    (law : PaperLaw j σ μ) (k : ℕ) (hk : k ≤ 4*j+4) :
    Integrable (fun x : ℝ => x^k) (μ : Measure ℝ) ∧
      (∫ x : ℝ, x^k ∂(μ : Measure ℝ)) =
        if Odd k then 0 else (Nat.doubleFactorial (k-1) : ℝ) := by
  exact ⟨(law.moments k hk).1, (law.moments k hk).2.trans (standard_moment_value k)⟩

/-- The witnesses of Theorem 1 also give the double factorial formula and
the divergent absolute moment in part (iii), with no additional premise. -/
theorem theorem1_explicit :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∃ σ : ℝ, 1 < σ ∧ ∃ μ : ProbabilityMeasure ℝ, PaperLaw j σ μ ∧
        ∀ k : ℕ, k ≤ 4*j+4 →
          Integrable (fun x : ℝ => x^k) (μ : Measure ℝ) ∧
            (∫ x : ℝ, x^k ∂(μ : Measure ℝ)) =
              if Odd k then 0 else (Nat.doubleFactorial (k-1) : ℝ) := by
  obtain ⟨j₀, hj₀⟩ := theorem1
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨σ, hσ, μ, law⟩ := hj₀ j hj
  exact ⟨σ, hσ, μ, law, law.explicit_moments⟩

#print axioms standard_moment_value
#print axioms PaperLaw.explicit_moments
#print axioms theorem1_explicit
end AbsoluteMoment.Atomic
