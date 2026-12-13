import CentralSeries

/-!
# The local analytic solution of the reciprocal equation

The substitution s = ur gives a fixed kernel on (0,1) with moments
Kₙ. The Catalan majorant permits termwise integration on this interval.
The resulting radii solve the equation on every interval on which the
analytic parameter stays sufficiently small.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section

namespace AbsoluteMoment.Atomic.Central

def kernel (J r : ℝ) := 2 / Real.Gamma J * (1-r)^(J-1) * √r

/-- Kₙ is the n-th moment of r^(J+1) against the normalized Volterra
kernel. -/
def moments (J : ℝ) (n : ℕ) :=
  ∫ r in Ioo (0:ℝ) 1, kernel J r * (r^(J+1))^n

def H (J : ℝ) := solution (moments J)

variable {J κ z u : ℝ} {V : ℝ → ℝ}

lemma kernel_continuous (hJ : 1 ≤ J) : Continuous (kernel J) := by
  unfold kernel
  exact (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
    (fun _ => Or.inr (by linarith)))).mul Real.continuous_sqrt

lemma kernel_pos (hJ : 1 ≤ J) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < kernel J r := by
  have : 0 < J := by linarith
  have := hr.1
  have := sub_pos.mpr hr.2
  unfold kernel
  positivity

private lemma km_continuous (hJ : 1 ≤ J) (n : ℕ) :
    Continuous (fun r => kernel J r * (r^(J+1))^n) :=
  (kernel_continuous hJ).mul ((Real.continuous_rpow_const (by linarith)).pow _)

private lemma km_integrable (hJ : 1 ≤ J) (n : ℕ) :
    IntegrableOn (fun r => kernel J r * (r^(J+1))^n) (Ioo 0 1) :=
  ((km_continuous hJ n).integrableOn_Icc).mono_set Ioo_subset_Icc_self

lemma moments_pos (hJ : 1 ≤ J) (n : ℕ) : 0 < moments J n := by
  have hp (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : 0 < kernel J r * (r^(J+1))^n :=
    mul_pos (kernel_pos hJ hr) (pow_pos (Real.rpow_pos_of_pos hr.1 _) n)
  have ha : (0:ℝ → ℝ) ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (fun r => kernel J r * (r^(J+1))^n) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr => (hp r hr).le
  unfold moments
  rw [setIntegral_pos_iff_support_of_nonneg_ae ha (km_integrable hJ n)]
  refine lt_of_lt_of_le (show 0 < volume (Ioo (0:ℝ) 1) from
    isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr zero_lt_one)) (measure_mono ?_)
  exact fun r hr => ⟨(hp r hr).ne',hr⟩

lemma moments_bound (hJ : 1 ≤ J) (n : ℕ) : |moments J n| ≤ moments J 0 := by
  rw [abs_of_pos (moments_pos hJ n)]
  refine integral_mono_ae (km_integrable hJ n) (km_integrable hJ 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [pow_zero]
  exact mul_le_mul_of_nonneg_left (pow_le_one₀ (Real.rpow_nonneg hr.1.le _)
    (Real.rpow_le_one hr.1.le hr.2.le (by linarith))) (kernel_pos hJ hr).le

@[simp] lemma H_zero (J : ℝ) : H J 0 = 1 := solution_zero _

lemma H_analytic (hJ : 1 ≤ J) : AnalyticAt ℝ (H J) 0 :=
  (solution_power (moments_pos hJ 0) (moments_bound hJ)).analyticAt

lemma H_deriv (hJ : 1 ≤ J) : HasDerivAt (H J) (-moments J 0) 0 :=
  solution_deriv (moments_pos hJ 0) (moments_bound hJ)

private lemma H_integral (hJ : 1 ≤ J) (hz : 4*moments J 0*|z| < 1) :
    (∫ r in Ioo (0:ℝ) 1, kernel J r * H J (z*r^(J+1))) =
      ∑' n, moments J n * (coeff (moments J) n * z^n) := by
  let f (n : ℕ) (r : ℝ) := kernel J r * (r^(J+1))^n * (coeff (moments J) n * z^n)
  have hi (n : ℕ) : IntegrableOn (f n) (Ioo 0 1) := (km_integrable hJ n).mul_const _
  have hs : Summable (fun n => ∫ r in Ioo (0:ℝ) 1, ‖f n r‖) := by
    refine (solution_summable (moments_pos hJ 0) (moments_bound hJ) hz).mul_left
      (moments J 0) |>.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    intro n
    calc
      _ = moments J n * ‖coeff (moments J) n * z^n‖ := by
        rw [moments, ← integral_mul_const]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        dsimp only [f]
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (kernel_pos hJ hr).le
          (pow_nonneg (Real.rpow_nonneg hr.1.le _) n))]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (moments_bound hJ n))
                  (norm_nonneg _)
  have hsum (r : ℝ) : kernel J r * H J (z*r^(J+1)) = ∑' n, f n r := by
    rw [H, solution_eq, ← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold f
    rw [mul_pow z]
    ring
  simp_rw [hsum]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  exact tsum_congr fun n => integral_mul_const _ _

/-- The analytic series solves the normalized reciprocal equation throughout the
stated interval. -/
theorem H_equation (hJ : 1 ≤ J) (hz : 4*moments J 0*|z| < 1) :
    H J z * (1 + z * ∫ r in Ioo (0:ℝ) 1, kernel J r * H J (z*r^(J+1))) = 1 := by
  rw [H_integral hJ hz]
  exact solution_identity (moments_pos hJ 0) (moments_bound hJ) hz


private lemma scale_Ioo (hu : 0 < u) (f : ℝ → ℝ) :
    (∫ s in Ioo 0 u, f s) = u * ∫ r in Ioo (0:ℝ) 1, f (u*r) := by
  simp_rw [← integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le hu.le,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left f hu.ne', mul_zero, mul_one,
    smul_eq_mul, mul_inv_cancel_left₀ hu.ne']

/-- The local formula for the radius before cutting off the profile. -/
def radius (J κ u : ℝ) := √(2*u) * H J (κ*u^(J+1))

private lemma radius_convolution (J κ : ℝ) (hu : 0 < u)
    (he : ∀ s, 0 < s → s < u → V s = radius J κ s) :
    √(2*u) * (κ / Real.Gamma J * volterra J V u) =
      κ*u^(J+1) * ∫ r in Ioo (0:ℝ) 1, kernel J r * H J (κ*u^(J+1)*r^(J+1)) := by
  rw [volterra, scale_Ioo hu]
  simp_rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  have hr0 := hr.1
  rw [he _ (mul_pos hu hr0) (mul_lt_of_lt_one_right hu hr.2), radius, kernel,
    show u-u*r = u*(1-r) by ring, Real.mul_rpow hu.le (sub_nonneg.mpr hr.2.le),
    Real.mul_rpow hu.le hr0.le, ← mul_assoc κ, ← mul_assoc 2 u r,
    Real.sqrt_mul (by positivity : 0 ≤ 2*u)]
  have hmul : u^(J+1) = u^(J-1) * u^2 := by
    rw [show J+1 = J-1+(2:ℝ) by ring, Real.rpow_add hu, Real.rpow_two]
  have hs := Real.sq_sqrt (by positivity : 0 ≤ u*2)
  rw [hmul]
  ring_nf
  rw [hs]
  ring

/-- The local analytic branch solves the prescribed reciprocal equation.
The convolution may use any extension beyond the end of the local range. -/
theorem radius_equation (hJ : 1 ≤ J) (κ : ℝ) (hu : 0 < u)
    (hz : 4*moments J 0*|κ*u^(J+1)| < 1)
    (he : ∀ s, 0 < s → s ≤ u → V s = radius J κ s) :
    gap V u = κ / Real.Gamma J * volterra J V u := by
  have hcon := radius_convolution J κ hu (fun s hs hsu => he s hs hsu.le)
  have heq := H_equation hJ hz
  rw [← hcon] at heq
  have hV : H J (κ*u^(J+1)) ≠ 0 := left_ne_zero_of_mul_eq_one heq
  have hS : 0 < √(2*u) := by positivity
  rw [gap, he u hu le_rfl, radius]
  have hG := Real.Gamma_pos_of_pos (show 0 < J by linarith)
  field_simp at heq ⊢
  linarith

end AbsoluteMoment.Atomic.Central

