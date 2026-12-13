import EnvelopePeak

/-!
# Polynomial and exponential losses on one band

The square root of the larger branch absorbs any fixed polynomial
and exponential loss in X once the depth loss is large enough. The
explicit allowance has a summable weighted budget independent of N.
At an exceptional representative the next level controls the extra
imaginary displacement.
-/

open Set Filter Real
open SectionSeven
open SectionNine (dyad Window Profile Symbol ScaledAt)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


def budgetFactor (r : ℕ) (C : ℝ) := 3072 * Real.exp ((r:ℝ)+C+7)

lemma budgetFactor_pos (r : ℕ) (C : ℝ) : 0 < budgetFactor r C := by
  unfold budgetFactor
  positivity

lemma budgetFactor_six (r : ℕ) {C : ℝ} (hC : 0 ≤ C) : 6 ≤ budgetFactor r C := by
  have he : 1 ≤ Real.exp ((r:ℝ)+C+7) := Real.one_le_exp_iff.mpr (by positivity)
  unfold budgetFactor
  linarith

private lemma budget_exp (r : ℕ) (C x : ℝ) (hx : 0 < x) :
    ((1+x)^r * Real.exp (C*x)) * ((1+x)^6 * Real.exp x) ≤
      Real.exp (((r:ℝ)+C+7)*x) := by
  have h1 : 1+x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc
    _ ≤ (Real.exp x ^ r * Real.exp (C*x)) * (Real.exp x ^ 6 * Real.exp x) := by
      gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      push_cast
      congr 1
      ring

lemma peak_budget_aux {k ℓ : ℕ} {ξ C : ℝ} (r : ℕ) (hC : 0 ≤ C)
    (hL : (r:ℝ)+C+20 ≤ S.loss ℓ) (hξ : ξ ∈ Window k) :
    Real.exp (((r:ℝ)+C+7)*X S.n k ℓ) * Real.sqrt (S.peak ℓ ξ) ≤
      budgetFactor r C * S.allowance k ℓ := by
  have hp := S.X_pos k ℓ
  have ha := S.allowance_pos k ℓ
  rcases le_total (X S.n k ℓ) 1 with hx|hx
  · have h : Real.exp (((r:ℝ)+C+7)*X S.n k ℓ) ≤ Real.exp ((r:ℝ)+C+7) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hx)
    exact (mul_le_mul h (S.peak_small hξ hx) (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans_eq
      (by unfold budgetFactor; ring)
  · refine (mul_le_mul_of_nonneg_left (S.peak_large hξ hx) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    calc
      _ ≤ Real.exp (-(X S.n k ℓ)) := Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_right hL hp.le])
      _ ≤ 1 / X S.n k ℓ := by
        rw [Real.exp_neg,← one_div]
        exact one_div_le_one_div_of_le hp (by linarith [Real.add_one_le_exp (X S.n k ℓ)])
      _ ≤ 6 * S.allowance k ℓ :=
        (div_le_iff₀ hp).mpr (by linarith [S.allowance_large k ℓ hx])
      _ ≤ _ := mul_le_mul_of_nonneg_right (budgetFactor_six r hC) ha.le

/-- Uniform domination on the entire dyadic band, including its boundary. -/
theorem peak_budget {k ℓ : ℕ} {ξ C : ℝ} (r : ℕ) (hC : 0 ≤ C)
    (hL : (r:ℝ)+C+20 ≤ S.loss ℓ) (hξ : ξ ∈ Window k) :
    (1+X S.n k ℓ)^r * Real.exp (C*X S.n k ℓ) * Real.sqrt (S.peak ℓ ξ) ≤
      budgetFactor r C * S.E k ℓ := by
  have hp := S.X_pos k ℓ
  have hw : 0 < (1+X S.n k ℓ)^6 * Real.exp (X S.n k ℓ) := by positivity
  apply le_of_mul_le_mul_right _ hw
  rw [mul_right_comm _ (Real.sqrt _),mul_assoc (budgetFactor r C),
    mul_comm (S.E k ℓ),S.E_weighted]
  exact (mul_le_mul_of_nonneg_right (budget_exp r C _ hp) (Real.sqrt_nonneg _)).trans
    (S.peak_budget_aux r hC hL hξ)

theorem peak_budget_fixed {k ℓ : ℕ} {ξ : ℝ} (hξ : ξ ∈ Window k) :
    (1+X S.n k ℓ)^4 * Real.sqrt (S.peak ℓ ξ) ≤ budgetFactor 4 0 * S.E k ℓ := by
  have hL : (↑(4:ℕ):ℝ)+0+20 ≤ S.loss ℓ := by
    push_cast
    linarith [S.loss_lower ℓ,S.log_large]
  simpa only [zero_mul,Real.exp_zero,mul_one] using
    S.peak_budget 4 (by norm_num : (0:ℝ) ≤ 0) hL hξ

lemma peak_le_sqrt (ℓ : ℕ) (ξ : ℝ) : S.peak ℓ ξ ≤ Real.sqrt (S.peak ℓ ξ) := by
  exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right (S.peak_pos _ _).le (S.peak_le_one _ _))

lemma peak_budget_linear {k ℓ : ℕ} {ξ : ℝ} (hξ : ξ ∈ Window k) :
    (1+X S.n k ℓ)^4 * S.peak ℓ ξ ≤ budgetFactor 4 0 * S.E k ℓ :=
  (mul_le_mul_of_nonneg_left (S.peak_le_sqrt ℓ ξ) (by positivity)).trans (S.peak_budget_fixed hξ)

/-- The extra imaginary increment at a large representative costs at
most half of the current peak exponent when combined with its weight. -/
theorem exceptional_peak (ℓ : ℕ) (ξ : ℝ) :
    Real.exp (-(S.loss ℓ/2)) * Real.exp (2*π*|ξ| *(S.increment (ℓ+1)/8)) *
      S.peak ℓ ξ ≤ Real.sqrt (S.peak ℓ ξ) := by
  have hp := S.peak_pos ℓ ξ
  have ht : 0 ≤ S.loss ℓ * (|ξ| / S.k ℓ) :=
    mul_nonneg (S.loss_pos _).le (div_nonneg (abs_nonneg _) (S.k_pos _).le)
  have he : 2*π*|ξ| *(S.increment (ℓ+1)/8) = S.loss ℓ * (|ξ| / S.k ℓ) / 8 := by
    have hk := S.k_pos ℓ
    rw [increment]
    field_simp
  rw [he,← Real.exp_add]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,sq (S.peak ℓ ξ),←mul_assoc]
  apply mul_le_of_le_one_left hp.le
  rw [mul_comm]
  apply le_trans _ (S.peak_le_one (ℓ+1) ξ)
  rw [S.peak_succ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp.le

theorem eventually_loss (C : ℝ) :
    ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N → ∀ ℓ, C ≤ S.loss ℓ := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,h⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop C))
  exact ⟨N₀,fun S hS ℓ => by linarith [S.loss_lower ℓ,S.log_pos,h S.N hS]⟩

end SectionFive.Scale
