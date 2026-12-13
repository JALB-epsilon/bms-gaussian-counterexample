import IntervalSplit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rescaling the central and side profiles

The central discrepancy scales by σ. Its unweighted integral scales by
σ⁻¹. The side integral is the complex interval integral, followed by
taking its real part, as in the paper.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace AbsoluteMoment.Atomic

/-- The integrand in the central-interval lemma. -/
def centralKernel (Φ : ℝ → ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  (Φ w ^ n - Real.exp (-(n:ℝ)*w^2/2)) / w^2

private lemma central_rescale {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ → ℝ) (n : ℕ) :
    defect σ n (fun t => (Φ (σ*t) : ℂ)) =
      (fun t => σ^2 * centralKernel Φ n (σ*t)) := by
  funext t
  simp only [defect, centralKernel, ← Complex.ofReal_pow, Complex.ofReal_re,
    mul_pow, ← mul_assoc]
  rw [← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hσ.ne')]

/-- Absolute integrability is preserved by the change of variables. -/
theorem central_integrable_scaled {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ → ℝ) (n : ℕ)
    (hi : Integrable (centralKernel Φ n)) :
    Integrable (defect σ n (fun t => (Φ (σ*t) : ℂ))) := by
  rw [central_rescale hσ Φ n]
  exact ((integrable_comp_mul_left_iff _ hσ.ne').mpr hi).const_mul _

theorem centralU_scaled {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ → ℝ) (n : ℕ) :
    centralU σ (fun t => Φ (σ*t)) n = ∫ w, centralKernel Φ n w := by
  unfold centralU
  change (∫ t, defect σ n (fun t => (Φ (σ*t) : ℂ)) t) / σ = _
  rw [central_rescale hσ Φ n, integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hσ), smul_eq_mul]
  field_simp

theorem centralQ_scaled {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ → ℝ) (n : ℕ) :
    centralQ σ (fun t => Φ (σ*t)) n = ∫ w, Φ w ^ n := by
  unfold centralQ
  rw [Measure.integral_comp_mul_left (fun w => Φ w ^ n), abs_of_pos (inv_pos.mpr hσ),
    smul_eq_mul]
  field_simp

/-- The coefficient in the central equation is exactly
the coefficient required by the return profile, for arbitrary J > 0. -/
theorem central_estimate_scaled {σ A : ℝ} (hσ : 0 < σ) (hA : 0 < A)
    (c J : ℝ) (Φ : ℝ → ℝ) (n : ℕ)
    (h : |(∫ w, centralKernel Φ n w) +
      c / (4*π^2*σ^2*A^J) * (n : ℝ)^(-J) * (∫ w, Φ w ^ n)| ≤ 1 / σ^(25*n)) :
    |centralU σ (fun t => Φ (σ*t)) n +
      c * (A*n)^(-J) / (4*π^2*σ^2) * centralQ σ (fun t => Φ (σ*t)) n| ≤
      1 / σ^(25*n) := by
  rw [centralU_scaled hσ, centralQ_scaled hσ, Real.mul_rpow hA.le (Nat.cast_nonneg n),
    Real.rpow_neg hA.le]
  convert h using 2
  ring

/-- The remainder in the return lemma, with A = 1000 log σ. -/
theorem return_exp_scale {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Real.exp (-(1000 * Real.log σ) * n / 8) = 1 / σ^(125*n) := by
  rw [show -(1000 * Real.log σ) * n / 8 = -((↑(125*n) : ℝ) * Real.log σ) from
    by push_cast; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hσ, one_div]

/-- A second-order error near zero already gives the absolute
integrability needed in the central substitution. -/
theorem centralKernel_integrable {α : ℕ} (hα : 2 ≤ α) (Φ : ℝ → ℝ)
    (hΦ : Continuous Φ) (hΦle : ∀ w, |Φ w| ≤ 1)
    (ht : (fun w => Φ w - Real.exp (-w^2/2)) =O[𝓝 0] (fun w : ℝ => |w|^α))
    (n : ℕ) : Integrable (centralKernel Φ n) := by
  obtain ⟨c, hc, hb⟩ := Asymptotics.isBigO_iff'.mp ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hb
  let a := min ε 1
  have ha : 0 < a := lt_min hε zero_lt_one
  let B := 2*c*n + 2*(1+1/a^2)
  apply (integrable_inv_one_add_sq.const_mul B).mono'
  · have : Measurable (centralKernel Φ n) := by
      unfold centralKernel
      fun_prop
    exact this.aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  let y := Real.exp (-w^2/2)
  have hy : |y| ≤ 1 := by
    dsimp [y]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := sq_nonneg w
    linarith
  have hye : Real.exp (-(n:ℝ)*w^2/2) = y^n := by
    rw [show -(n:ℝ)*w^2/2 = (n:ℝ) * (-w^2/2) from by ring, Real.exp_nat_mul]
  simp only [Real.norm_eq_abs, centralKernel, hye, abs_div, abs_of_nonneg (sq_nonneg w),
    ← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity)]
  by_cases hw : |w| < a
  · have hw' : |w| ≤ 1 := hw.le.trans (min_le_right _ _)
    have hn : |Φ w - y| ≤ c*w^2 := by
      have h := hball (show w ∈ Metric.ball 0 ε by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact hw.trans_le (min_le_left _ _))
      change ‖Φ w - Real.exp (-w^2/2)‖ ≤ c * ‖|w|^α‖ at h
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs] at h
      apply h.trans
      rw [← sq_abs w]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) hw' hα) hc.le
    have hmain : |Φ w ^ n - y ^ n| / w ^ 2 ≤ c * n := by
      by_cases hw0 : w = 0
      · simp [hw0]; positivity
      rw [div_le_iff₀ (by positivity)]
      calc
        _ ≤ _ := abs_pow_sub_pow_le _ _ _
        _ ≤ |Φ w - y| * n := mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le (hΦle w) hy))
        _ ≤ c * w ^ 2 * n := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = _ := by ring
    have hs : 1+w^2 ≤ 2 := by nlinarith [sq_abs w, pow_le_one₀ (abs_nonneg _) hw' (n := 2)]
    calc
      _ ≤ c*n*2 := mul_le_mul hmain hs (by positivity) (by positivity)
      _ ≤ B := by unfold B; nlinarith [show 0 < 1/a^2 by positivity]
  · have hw' : a ≤ |w| := le_of_not_gt hw
    have hsq : a^2 ≤ w^2 := by nlinarith [sq_abs w]
    have hp : 0 < w^2 := (sq_pos_of_pos ha).trans_le hsq
    have hw0 : w ≠ 0 := by intro h; simp [h] at hp
    have htwo : |Φ w ^ n - y ^ n| ≤ 2 :=
      (abs_sub _ _).trans (by
        rw [abs_pow, abs_pow]
        exact (add_le_add (pow_le_one₀ (abs_nonneg _) (hΦle w))
          (pow_le_one₀ (abs_nonneg _) hy)).trans (by norm_num))
    calc
      _ ≤ (2 / w^2) * (1+w^2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htwo hp.le) (by positivity)
      _ = 2*(1+1/w^2) := by
        field_simp
        ring
      _ ≤ 2*(1+1/a^2) := by gcongr
      _ ≤ B := le_add_of_nonneg_left (by positivity)


/-- Series in the normalized side interval. -/
def sideSeries (σ : ℝ) (z : ℤ → ℂ) (n : ℕ) (w : ℝ) : ℂ :=
  ∑' q : ℤ, z q ^ n / (((π/2+2*π*q+w/σ)^2 : ℝ) : ℂ)

/-- Complex integrand in the equation of the side-interval lemma. -/
def sideKernel (σ δ : ℝ) (G : ℝ → ℂ) (z : ℤ → ℂ) (n : ℕ) (w : ℝ) : ℂ :=
  (δ : ℂ)^n * G w ^ n * sideSeries σ z n w

private def sideMajorant (q : ℤ) : ℝ := (if q = 0 then 1 else 0) + 1 / (q : ℝ)^2

private lemma summable_sideMajorant : Summable sideMajorant := by
  have h : Summable (fun q : ℤ => if q = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  exact h.add ((Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num))

private lemma sideLocation {σ w : ℝ} (hσ : 3 ≤ σ) (hw : |w| ≤ 1) :
    1 ≤ π/2+w/σ ∧ π/2+w/σ ≤ 2 := by
  have hσ0 : 0 < σ := by linarith
  have hh : |w/σ| ≤ 1/3 := by
    rw [abs_div, abs_of_pos hσ0]
    exact (div_le_div_of_nonneg_right hw hσ0.le).trans
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) hσ)
  rcases abs_le.mp hh with ⟨h₁, h₂⟩
  constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_d2]

private lemma sideDenom {σ w : ℝ} (hσ : 3 ≤ σ) (hw : |w| ≤ 1) (q : ℤ) :
    1 ≤ (π/2+2*π*q+w/σ)^2 ∧ (q:ℝ)^2 ≤ (π/2+2*π*q+w/σ)^2 := by
  obtain ⟨h1,h2⟩ := sideLocation hσ hw
  by_cases hq : q = 0
  · subst q
    simp only [Int.cast_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    constructor <;> nlinarith [sq_nonneg (π/2+w/σ)]
  have hall : (1:ℝ) ≤ |(q:ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have hq2 : |(q:ℝ)| ≤ |π/2+2*π*q+w/σ| := by
    have h := abs_sub (π/2+2*π*q+w/σ) (π/2+w/σ)
    rw [show π/2+2*π*q+w/σ-(π/2+w/σ) = 2*π*q from by ring,
      abs_mul, abs_of_pos (show 0 < 2*π by positivity),
      abs_of_pos (show 0 < π/2+w/σ by linarith)] at h
    nlinarith [Real.pi_gt_three]
  have hsq := mul_self_le_mul_self (abs_nonneg _) hq2
  constructor <;> nlinarith [sq_abs (q:ℝ), sq_abs (π/2+2*π*q+w/σ)]

private lemma sideTerm_le {σ : ℝ} (hσ : 3 ≤ σ) {z : ℤ → ℂ} (hz : ∀ q, ‖z q‖ ≤ 1)
    (n : ℕ) (q : ℤ) (w : ℝ) (hw : |w| ≤ 1) :
    ‖z q ^ n / (((π/2+2*π*q+w/σ)^2 : ℝ) : ℂ)‖ ≤ sideMajorant q := by
  obtain ⟨h₁, h₂⟩ := sideDenom hσ hw q
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (π/2+2*π*q+w/σ)), norm_pow]
  apply (div_le_div_of_nonneg_right
    (pow_le_one₀ (norm_nonneg _) (hz q) (n := n)) (sq_nonneg _)).trans
  by_cases hq : q = 0
  · apply (div_le_self zero_le_one h₁).trans
    simp [sideMajorant, hq]
  · have hpos : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    simp only [sideMajorant, if_neg hq, zero_add]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) h₂

theorem sideSeries_summable {σ : ℝ} (hσ : 3 ≤ σ)
    {z : ℤ → ℂ} (hz : ∀ q, ‖z q‖ ≤ 1) (n : ℕ) {w : ℝ} (hw : |w| ≤ 1) :
    Summable (fun q : ℤ => z q ^ n / (((π/2+2*π*q+w/σ)^2 : ℝ) : ℂ)) :=
  summable_sideMajorant.of_norm_bounded (fun q => sideTerm_le hσ hz n q w hw)

theorem sideSeries_continuousOn {σ : ℝ} (hσ : 3 ≤ σ)
    {z : ℤ → ℂ} (hz : ∀ q, ‖z q‖ ≤ 1) (n : ℕ) :
    ContinuousOn (sideSeries σ z n) (Icc (-1) 1) := by
  apply continuousOn_tsum _ summable_sideMajorant
    (fun q w hw => sideTerm_le hσ hz n q w (abs_le.mpr hw))
  intro q
  refine continuousOn_const.div (by fun_prop) ?_
  intro w hw
  have h := (sideDenom hσ (abs_le.mpr hw) q).1
  exact Complex.ofReal_ne_zero.mpr (by linarith)

/-- Pointwise equality of the interval expression and its rescaled
complex series. Only nonzero values of G use the convergence theorem. -/
theorem sideKernel_re_grid {σ : ℝ} (hσ : 3 ≤ σ) (δ : ℝ) (G : ℝ → ℂ) (z : ℤ → ℂ)
    (hs : ∀ w : ℝ, 1 < |w| → G w = 0) (hz : ∀ q, ‖z q‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) (v : ℝ) :
    (sideKernel σ δ G z n (σ*(v-π/2))).re =
      ∑' q : ℤ, (((δ:ℂ) * G (σ*(v-π/2)) * z q)^n).re / (2*π*q+v)^2 := by
  by_cases hw : 1 < |σ*(v-π/2)|
  · simp [sideKernel, hs _ hw, zero_pow hn.ne']
  have hσ0 : 0 < σ := by linarith
  let w := σ*(v-π/2)
  have ha := (sideSeries_summable hσ hz n (le_of_not_gt hw)).mul_left
    ((δ:ℂ)^n * G w ^ n)
  change ((δ:ℂ)^n * G w ^ n * sideSeries σ z n w).re = _
  rw [sideSeries, ← tsum_mul_left, Complex.re_tsum ha]
  refine tsum_congr (fun q => ?_)
  have hq : π/2+2*π*q+w/σ = 2*π*q+v := by
    unfold w
    rw [mul_div_cancel_left₀ _ hσ0.ne']
    ring
  rw [hq, ← mul_div_assoc, Complex.div_ofReal_re, mul_pow, mul_pow]

/-- Transfer the normalized complex side integral to one real cell.
All sums are absolutely convergent on the active interval. -/
theorem side_scaled {σ δ r : ℝ} (hσ : 3 ≤ σ) (G : ℝ → ℂ) (z : ℤ → ℂ)
    (hG : Continuous G) (hs : ∀ w : ℝ, 1 < |w| → G w = 0) (hz : ∀ q, ‖z q‖ ≤ 1)
    {n : ℕ} (hn : 0 < n)
    (hside : (∫ w in (-1:ℝ)..1, sideKernel σ δ G z n w).re = r) :
    (∫ v : ℝ, ∑' q : ℤ, (((δ:ℂ) * G (σ*(v-π/2)) * z q)^n).re / (2*π*q+v)^2) = r / σ := by
  have hσ0 : 0 < σ := by linarith
  let K := sideKernel σ δ G z n
  have hK : ContinuousOn K (Icc (-1) 1) := by
    unfold K sideKernel
    exact (continuousOn_const.mul (hG.continuousOn.pow n)).mul
      (sideSeries_continuousOn hσ hz n)
  have hsK (w : ℝ) (hw : w ∉ Icc (-1 : ℝ) 1) : (K w).re = 0 := by
    have hw' : 1 < |w| := lt_of_not_ge (fun h => hw (abs_le.mp h))
    simp [K, sideKernel, hs _ hw', zero_pow hn.ne']
  have hh : (∫ w, (K w).re) = r := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsK]
    have hk' : (∫ w in Icc (-1 : ℝ) 1, (K w).re) =
        (∫ w in Icc (-1:ℝ) 1, K w).re :=
      integral_re (hK.integrableOn_Icc (μ := volume))
    rw [hk', integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    exact hside
  simp_rw [← sideKernel_re_grid hσ δ G z hs hz hn]
  rw [integral_sub_right_eq_self (fun t => (K (σ*t)).re) (π/2),
    Measure.integral_comp_mul_left (fun w => (K w).re) σ, hh,
    abs_of_pos (inv_pos.mpr hσ0), smul_eq_mul, inv_mul_eq_div]


#print axioms central_integrable_scaled
#print axioms centralU_scaled
#print axioms centralQ_scaled
#print axioms central_estimate_scaled
#print axioms return_exp_scale
#print axioms centralKernel_integrable
#print axioms sideSeries_summable
#print axioms sideSeries_continuousOn
#print axioms sideKernel_re_grid
#print axioms side_scaled

end AbsoluteMoment.Atomic

