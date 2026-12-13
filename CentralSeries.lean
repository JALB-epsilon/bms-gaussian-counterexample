import CentralLaplace
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Analysis.Analytic.OfScalars

/-!
# A convergent series for the nonlinear equation

The coefficient recurrence comes from clearing the denominator of the
local Volterra equation. Catalan numbers bound the absolute values.
The Cauchy product then proves the nonlinear identity on an interval,
without using a complex fixed point theorem.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open FormalMultilinearSeries

/-- Coefficients of the reciprocal equation with kernel moments K. -/
def coeff (K : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => -∑ i : Fin (n+1), coeff K i.val * (K (n - i.val) * coeff K (n - i.val))
termination_by n => n
decreasing_by all_goals omega

variable {K : ℕ → ℝ} {M z : ℝ}

@[simp] lemma coeff_zero (K : ℕ → ℝ) : coeff K 0 = 1 := by rw [coeff]

lemma coeff_one (K : ℕ → ℝ) : coeff K 1 = -K 0 := by
  rw [coeff]
  simp

private lemma catalan_le (n : ℕ) : catalan n ≤ 4^n := by
  rw [catalan_eq_centralBinom_div]
  apply (Nat.div_le_self _ _).trans
  unfold Nat.centralBinom
  apply (Nat.choose_le_two_pow _ _).trans_eq
  rw [pow_mul]
  norm_num

private lemma coeff_catalan (hM : 0 < M) (hb : ∀ n, |K n| ≤ M) (n : ℕ) :
    |coeff K n| ≤ (catalan n:ℝ) * M^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff, abs_neg, catalan_succ, Nat.cast_sum, Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Nat.cast_mul, abs_mul, abs_mul]
      have hi : i.val ≤ n := by omega
      calc
        _ ≤ ((catalan i.val:ℝ) * M^i.val) *
            (M * ((catalan (n-i.val):ℝ) * M^(n-i.val))) := by
              gcongr
              · exact ih _ i.isLt
              · exact hb _
              · exact ih _ (by omega)
        _ = _ := by
          have hp : M^i.val * M^(n-i.val) * M = M^(n+1) := by
            rw [← pow_add, Nat.add_sub_of_le hi, pow_succ]
          rw [← hp]
          ring

/-- Catalan majorization gives a positive convergence radius for the power
series. -/
lemma coeff_bound (hM : 0 < M) (hb : ∀ n, |K n| ≤ M) (n : ℕ) :
    |coeff K n| ≤ (4*M)^n := by
  refine (coeff_catalan hM hb n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast catalan_le n) (by positivity)

/-- Candidate analytic solution. -/
def solution (K : ℕ → ℝ) (z : ℝ) : ℝ := ofScalarsSum (coeff K) z

lemma solution_eq (K : ℕ → ℝ) (z : ℝ) :
    solution K z = ∑' n : ℕ, coeff K n * z^n := ofScalars_sum_eq _ _

@[simp] lemma solution_zero (K : ℕ → ℝ) : solution K 0 = 1 := by
  simp [solution]

lemma solution_power (hM : 0 < M) (hb : ∀ n, |K n| ≤ M) :
    HasFPowerSeriesAt (solution K) (ofScalars ℝ (coeff K)) 0 := by
  let R : NNReal := ⟨(4*M)⁻¹, by positivity⟩
  have hR : 0 < R := by
    change 0 < (4*M)⁻¹
    positivity
  have hrad : (R:ℝ≥0∞) ≤ (ofScalars ℝ (coeff K)).radius := by
    apply le_radius_of_bound _ 1
    intro n
    rw [ofScalars_norm, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (coeff_bound hM hb n) (by positivity : 0 ≤ (R:ℝ)^n)).trans
    rw [← mul_pow, show (4*M)*(R:ℝ) = 1 from mul_inv_cancel₀ (by positivity), one_pow]
  exact ⟨_, (ofScalars ℝ (coeff K)).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (ENNReal.coe_pos.mpr hR) hrad)⟩

lemma solution_deriv (hM : 0 < M) (hb : ∀ n, |K n| ≤ M) :
    HasDerivAt (solution K) (-K 0) 0 := by
  simpa only [ofScalars_apply_eq, coeff_one, one_pow, smul_eq_mul, mul_one] using
    (solution_power hM hb).hasDerivAt

lemma solution_summable (hM : 0 < M) (hb : ∀ n, |K n| ≤ M)
    (hz : 4*M*|z| < 1) : Summable (fun n => ‖coeff K n * z^n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (summable_geometric_of_lt_one (by positivity) hz)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow (4*M)]
  exact mul_le_mul_of_nonneg_right (coeff_bound hM hb n) (by positivity)


private lemma solution_summable_k (hM : 0 < M) (hb : ∀ n, |K n| ≤ M)
    (hz : 4*M*|z| < 1) : Summable (fun n => ‖K n * (coeff K n * z^n)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((solution_summable hM hb hz).mul_left M)
  intro n
  rw [norm_mul, Real.norm_eq_abs (K n)]
  exact mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)

private lemma coeff_tail (K : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    coeff K (n+1) * z^(n+1) =
      -(z * ∑ i ∈ Finset.range (n+1), (coeff K i * z^i) *
        (K (n-i) * (coeff K (n-i) * z^(n-i)))) := by
  rw [coeff, neg_mul, neg_inj, Finset.sum_mul, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : z^(n+1) = z^i.val * z^(n-i.val) * z := by
    rw [← pow_add, Nat.add_sub_of_le (show i.val ≤ n by omega), pow_succ]
  rw [hp]
  ring

/-- The coefficient recurrence holds as an identity of functions. -/
theorem solution_identity (hM : 0 < M) (hb : ∀ n, |K n| ≤ M)
    (hz : 4*M*|z| < 1) :
    solution K z * (1 + z * ∑' n, K n * (coeff K n * z^n)) = 1 := by
  have h0 := solution_summable hM hb hz
  have h1 := solution_summable_k hM hb hz
  have ht : solution K z = 1 + -(z * (solution K z * ∑' n, K n * (coeff K n * z^n))) := by
    rw [solution_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h0 h1,
      h0.of_norm.tsum_eq_zero_add, coeff_zero, pow_zero, one_mul, ← tsum_mul_left, ← tsum_neg]
    congr 1
    exact tsum_congr (coeff_tail K z)
  linarith

end AbsoluteMoment.Atomic.Central

