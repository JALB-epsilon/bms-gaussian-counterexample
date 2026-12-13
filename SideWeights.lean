import RescaleIntervals
import Mathlib.NumberTheory.ZetaValues

/-!
# The inverse-square weights on the side intervals

The zeroth coefficient dominates all remaining terms, uniformly in the
frequency sequence and the power n. The same summable majorant permits
integration of the side series term by term.
-/

noncomputable section
namespace AbsoluteMoment.Atomic.Side

open MeasureTheory Set Filter
open scoped Real Interval

def baseQ (q : ℤ) : ℝ := π/2 + 2*π*q
def wtQ (q : ℤ) := 1 / (baseQ q)^2
def argQ (σ : ℝ) (q : ℤ) := 1 / (σ*baseQ q)
def diagQ (z : ℤ → ℂ) (n : ℕ) := (∑' q, (wtQ q : ℂ) * z q^n).re

lemma baseQ_lower (q : ℤ) (hq : q ≠ 0) : 3*π/2 * |(q:ℝ)| ≤ |baseQ q| := by
  have hq' : (1:ℝ) ≤ |(q:ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have h := abs_sub (baseQ q) (π/2)
  rw [show baseQ q - π/2 = 2*π*q by unfold baseQ; ring, abs_mul,
    abs_of_pos (show 0 < 2*π by positivity), abs_of_pos (show 0 < π/2 by positivity)] at h
  nlinarith [Real.pi_pos]

lemma baseQ_one (q : ℤ) : 1 ≤ |baseQ q| := by
  by_cases hq : q = 0
  · subst q
    simp only [baseQ, Int.cast_zero, mul_zero, add_zero, abs_of_pos (show 0 < π/2 by positivity)]
    linarith [Real.pi_gt_three]
  have hq' : (1:ℝ) ≤ |(q:ℝ)| := by exact_mod_cast Int.one_le_abs hq
  exact le_trans ((show (1:ℝ) ≤ 3*π/2 by linarith [Real.pi_gt_three]).trans
    (le_mul_of_one_le_right (by positivity) hq')) (baseQ_lower _ hq)

lemma baseQ_ne (q : ℤ) : baseQ q ≠ 0 :=
  abs_pos.mp (by linarith [baseQ_one q])

lemma wtQ_pos (q : ℤ) : 0 < wtQ q := div_pos one_pos (sq_pos_of_ne_zero (baseQ_ne q))

lemma wtQ_zero : wtQ 0 = 4 / π^2 := by
  norm_num [wtQ, baseQ]
  ring

lemma abs_argQ_le {σ : ℝ} (hσ : 4 ≤ σ) (q : ℤ) : |argQ σ q| ≤ 1/σ := by
  have hs : 0 < σ := by linarith
  rw [argQ, abs_div, abs_mul, abs_one, abs_of_pos hs]
  exact div_le_div_of_nonneg_left zero_le_one hs (le_mul_of_one_le_right hs.le (baseQ_one _))

private def tail (q : ℤ) : ℝ := 4/(9*π^2) * (1/(q:ℝ)^2)

private lemma tail_sum : HasSum tail (4/27) := by
  have hh : HasSum (fun q : ℤ => (1:ℝ)/(q:ℝ)^2) (π^2/3) := by
    have h := HasSum.of_nat_of_neg (f := fun q : ℤ => (1:ℝ)/(q:ℝ)^2)
      (g := π^2/6) (g' := π^2/6) (by simpa using hasSum_zeta_two)
      (by simpa using hasSum_zeta_two)
    have hc : (π^2/6 + π^2/6 - 1 / ((0:ℤ):ℝ)^2) = π^2/3 := by
      simp
      ring
    rw [← hc]
    exact h
  convert hh.mul_left (4/(9*π^2)) using 1
  field_simp [Real.pi_ne_zero]
  ring

private lemma wtQ_le_tail (q : ℤ) (hq : q ≠ 0) : wtQ q ≤ tail q := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  unfold wtQ tail
  rw [← sq_abs (baseQ q)]
  calc
    _ ≤ 1 / (3*π/2 * |(q:ℝ)|)^2 := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      gcongr
      exact baseQ_lower q hq
    _ = _ := by rw [mul_pow, sq_abs]; field_simp; ring

theorem summable_wtQ : Summable wtQ := by
  apply ((hasSum_ite_eq (0:ℤ) (wtQ 0)).add tail_sum).summable.of_nonneg_of_le
    (fun q => (wtQ_pos q).le)
  intro q
  by_cases hq : q = 0
  · simp [hq, tail]
  · simpa only [if_neg hq, zero_add] using wtQ_le_tail q hq

lemma coeff_norm_le {z : ℤ → ℂ} (hz : ∀ q, ‖z q‖ ≤ 1) (n : ℕ) (q : ℤ) :
    ‖(wtQ q : ℂ) * z q ^ n‖ ≤ wtQ q := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wtQ_pos q)]
  exact mul_le_of_le_one_right (wtQ_pos _).le (pow_le_one₀ (norm_nonneg _) (hz _) )

theorem summable_weighted {z : ℤ → ℂ} (hz : ∀ q, ‖z q‖ ≤ 1) (n : ℕ) :
    Summable (fun q => (wtQ q : ℂ) * z q ^ n) :=
  summable_wtQ.of_norm_bounded (coeff_norm_le hz n)

theorem diagQ_lower {z : ℤ → ℂ} (h0 : z 0 = 1) (hz : ∀ q, ‖z q‖ ≤ 1) (n : ℕ) :
    4/π^2 - 4/27 ≤ diagQ z n := by
  have he := (hasSum_ite_eq (0:ℤ) (4/π^2)).sub tail_sum
  have hs := summable_weighted hz n
  rw [diagQ, Complex.re_tsum hs, ← he.tsum_eq]
  refine he.summable.tsum_le_tsum ?_ (Complex.hasSum_re hs.hasSum).summable
  intro q
  by_cases hq : q = 0
  · simp [hq, tail, h0]
    rw [wtQ_zero]
  · simp only [if_neg hq, zero_sub]
    have hh := (Complex.abs_re_le_norm _).trans ((coeff_norm_le hz n q).trans (wtQ_le_tail q hq))
    exact (abs_le.mp hh).1

theorem diagQ_uniform : ∃ c : ℝ, 0 < c ∧ ∀ z : ℤ → ℂ, z 0 = 1 →
    (∀ q, ‖z q‖ ≤ 1) → ∀ n : ℕ, c ≤ diagQ z n := by
  refine ⟨4/π^2 - 4/27, ?_, fun _ h0 hz n => diagQ_lower h0 hz n⟩
  rw [sub_pos]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith
    [Real.pi_lt_four, Real.pi_pos])

def qIntegrand (σ : ℝ) (G : ℝ → ℂ) (n : ℕ) (q : ℤ) (w : ℝ) : ℂ :=
  G w ^ n / (((1 + argQ σ q * w)^2 : ℝ) : ℂ)

lemma qIntegrand_norm_le {σ : ℝ} (hs : 4 ≤ σ)
    {G : ℝ → ℂ} (hG : ∀ w, ‖G w‖ ≤ 1) (n : ℕ) (q : ℤ)
    {w : ℝ} (hw : |w| ≤ 1) : ‖qIntegrand σ G n q w‖ ≤ 4 := by
  have hh : |argQ σ q * w| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans
      ((abs_argQ_le hs _).trans (div_le_div_of_nonneg_left one_pos.le (by norm_num) hs))
  have hb : (1:ℝ)/4 ≤ (1 + argQ σ q * w)^2 := by
    nlinarith [(abs_le.mp hh).1]
  rw [qIntegrand, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), div_le_iff₀ (by linarith)]
  linarith [pow_le_one₀ (norm_nonneg (G w)) (hG w) (n:=n)]

lemma scaledQ_term {σ : ℝ} (hs : 4 ≤ σ) (G : ℝ → ℂ) (z : ℤ → ℂ) (n : ℕ)
    (q : ℤ) (w : ℝ) :
    ((wtQ q : ℂ) * z q^n) * qIntegrand σ G n q w =
    G w ^ n * (z q ^ n / (((π/2+2*π*q+w/σ)^2 : ℝ) : ℂ)) := by
  have hs0 : 0 < σ := by linarith
  have hbase := baseQ_ne q
  have he : π/2+2*π*q+w/σ = baseQ q * (1 + argQ σ q * w) := by
    change baseQ q + _ = _
    rw [argQ]
    field_simp
  rw [he, wtQ, qIntegrand, mul_pow]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Dominated convergence on the original side interval. -/
theorem hasSum_sideQ {σ : ℝ} (hs : 4 ≤ σ) {G : ℝ → ℂ}
    (hc : Continuous G) (hG : ∀ w, ‖G w‖ ≤ 1)
    {z : ℤ → ℂ} (hz : ∀ q, ‖z q‖ ≤ 1) (n : ℕ) :
    HasSum (fun q => ((wtQ q : ℂ) * z q^n) *
      (∫ w in (-1:ℝ)..1, qIntegrand σ G n q w))
      (∫ w in (-1:ℝ)..1, G w ^ n * sideSeries σ z n w) := by
  let F (q : ℤ) (w : ℝ) := ((wtQ q : ℂ) * z q^n) * qIntegrand σ G n q w
  have hmem {w : ℝ} (hw : w ∈ Ι (-1:ℝ) 1) : |w| ≤ 1 := by
    rw [uIoc_of_le (by norm_num)] at hw
    exact abs_le.mpr ⟨hw.1.le, hw.2⟩
  have he (q : ℤ) : (wtQ q : ℂ) * z q ^ n *
      (∫ w in (-1:ℝ)..1, qIntegrand σ G n q w) =
      ∫ w in (-1:ℝ)..1, F q w := by
    unfold F
    erw [intervalIntegral.integral_const_mul]
    rfl
  simp_rw [he]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun q _ => wtQ q * 4) ?_ ?_ ?_ ?_ ?_
  · intro q
    unfold F qIntegrand
    apply Measurable.aestronglyMeasurable
    fun_prop
  · intro q
    apply Eventually.of_forall
    intro w hw
    unfold F
    rw [norm_mul]
    exact mul_le_mul (coeff_norm_le hz n q) (qIntegrand_norm_le hs hG n q (hmem hw))
      (norm_nonneg _) (wtQ_pos q).le
  · exact Eventually.of_forall fun _ _ => summable_wtQ.mul_right _
  · exact intervalIntegrable_const
  · apply Eventually.of_forall
    intro w hw
    simp_rw [F, scaledQ_term hs]
    exact (sideSeries_summable (by linarith : 3 ≤ σ) hz n (hmem hw)).hasSum.mul_left _

theorem sideQ_series {σ : ℝ} (hs : 4 ≤ σ) (δ : ℝ) {G : ℝ → ℂ}
    (hc : Continuous G) (hG : ∀ w, ‖G w‖ ≤ 1)
    {z : ℤ → ℂ} (hz : ∀ q, ‖z q‖ ≤ 1) (n : ℕ) :
    Summable (fun q => ((wtQ q : ℂ) * z q^n) *
      (∫ w in (-1:ℝ)..1, G w ^ n / (((1 + argQ σ q * w)^2 : ℝ):ℂ))) ∧
    (∫ w in (-1:ℝ)..1, sideKernel σ δ G z n w) =
      (δ : ℂ)^n * ∑' q, ((wtQ q : ℂ) * z q^n) *
        (∫ w in (-1:ℝ)..1, G w ^ n / (((1 + argQ σ q * w)^2 : ℝ):ℂ)) := by
  have hh := hasSum_sideQ hs hc hG hz n
  refine ⟨hh.summable, ?_⟩
  unfold qIntegrand at hh
  rw [hh.tsum_eq]
  simp only [sideKernel, mul_assoc]
  erw [intervalIntegral.integral_const_mul]
  rfl

end AbsoluteMoment.Atomic.Side

