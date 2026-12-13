import DensityTail
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Uniform estimates for the rate coordinate

The natural coordinates are z ↦ C exp(p z), where p=2 log(5)/J and
C=(1-exp(-p))⁻¹+1/4. Multiplying the derivative by neither a large nor
a small factor is necessary since 1 ≤ p C ≤ 1+2p. A residual in rate
coordinates gives a displacement error with absolute Lipschitz constant.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity SectionSix.Tree
open AtomicMellin (Sites rho Units₅ step step_pos uniformValue uniformValue_pos displacement)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionSix.Rate

variable {J : ℝ}
local notation "p" => step 5 J
local notation "C" => uniformValue 5 J

theorem normalization (hJ : 0 < J) : 1 ≤ p*C ∧ p*C ≤ 1+2*p := by
  have hp := step_pos (b:=5) (by decide) hJ
  have hr := ReturnBridge.rho_pos J
  have hs := sub_pos.mpr (ReturnBridge.rho_lt hJ)
  have he : 1 - rho 5 J ≤ p := by
    rw [rho]
    linarith [Real.add_one_le_exp (-p)]
  have hf : rho 5 J * (1+p) ≤ 1 := by
    rw [rho, Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp p]
  have he' := (one_le_div hs).mpr he
  have hf' : p / (1-rho 5 J) ≤ 1+p := (div_le_iff₀ hs).mpr (by nlinarith)
  rw [uniformValue, mul_add, ← div_eq_mul_inv]
  norm_num
  constructor <;> linarith

def slope (J : ℝ) (z : ℂ) := (↑(step 5 J * uniformValue 5 J):ℂ) * cexp (step 5 J * z)

lemma slope_eq (J : ℝ) (z : ℂ) : slope J z = (step 5 J:ℂ) * targetRate J z := by
  rw [slope,Complex.ofReal_mul,mul_assoc,targetRate]

lemma scaled_norm (hJ : 0 < J) (z : ℂ) : ‖(p:ℂ)*z‖ = p*‖z‖ := by
  rw [norm_mul,Complex.norm_of_nonneg (step_pos (b:=5) (by decide) hJ).le]

lemma slope_close (hJ : 0 < J) (hp : p ≤ 1/16) {z : ℂ} (hz : p*‖z‖ ≤ 1/16) :
    ‖slope J z - 1‖ ≤ 4*p*‖z‖ + 2*p := by
  have h0 := step_pos (b:=5) (by decide) hJ
  obtain ⟨hl,hu⟩ := normalization hJ
  have hx := Complex.norm_exp_sub_one_le (show ‖(p:ℂ)*z‖ ≤ 1 by
    rw [scaled_norm hJ]; linarith)
  rw [scaled_norm hJ] at hx
  rw [slope,show (↑(p*C):ℂ)*cexp ((p:ℂ)*z)-1 =
    (↑(p*C):ℂ)*(cexp ((p:ℂ)*z)-1) + ↑(p*C-1) by push_cast; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_of_nonneg (by linarith : 0 ≤ p*C)]
    rw [show 4*p*‖z‖ = 2*(2*(p*‖z‖)) by ring]
    exact mul_le_mul (by linarith) hx (norm_nonneg _) (by norm_num)
  rw [Complex.norm_of_nonneg (by linarith : 0 ≤ p*C-1)]
  linarith

lemma slope_bounds (hJ : 0 < J) (hp : p ≤ 1/16) {z : ℂ} (hz : p*‖z‖ ≤ 1/16) :
    1/2 ≤ ‖slope J z‖ ∧ ‖slope J z‖ ≤ 2 := by
  have h := (abs_norm_sub_norm_le (slope J z) 1).trans (slope_close hJ hp hz)
  rw [norm_one, abs_le] at h
  constructor <;> linarith

lemma change_eq (J : ℝ) (z d : ℂ) :
    targetRate J (z+d) - targetRate J z =
      targetRate J z * (cexp ((step 5 J:ℂ) * d) - 1) := by
  rw [targetRate,targetRate,mul_add,Complex.exp_add]
  ring

lemma change_bound (hJ : 0 < J) (hp : p ≤ 1/16) {z d : ℂ} (hz : p*‖z‖ ≤ 1/16)
    (hd : p*‖d‖ ≤ 1) :
    ‖targetRate J (z+d) - targetRate J z‖ ≤ 4*‖d‖ := by
  have hx := Complex.norm_exp_sub_one_le (show ‖(p:ℂ)*d‖ ≤ 1 by rwa [scaled_norm hJ])
  rw [scaled_norm hJ] at hx
  have hs := (slope_bounds hJ hp hz).2
  rw [slope_eq,scaled_norm hJ] at hs
  rw [change_eq,norm_mul]
  refine (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg d)]

theorem linearization (hJ : 0 < J) (hp : p ≤ 1/16) {z d : ℂ} (hz : p*‖z‖ ≤ 1/16)
    (hd : p*‖d‖ ≤ 1) :
    ‖targetRate J (z+d) - targetRate J z - slope J z * d‖ ≤ 2*p*‖d‖^2 := by
  have hx := Complex.norm_exp_sub_one_sub_id_le
    (show ‖(p:ℂ)*d‖ ≤ 1 by rwa [scaled_norm hJ])
  rw [scaled_norm hJ] at hx
  have hs := (slope_bounds hJ hp hz).2
  rw [slope_eq,scaled_norm hJ] at hs
  rw [change_eq,slope_eq,mul_comm (p:ℂ) (targetRate J z),mul_assoc (targetRate J z),← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans ?_
  have h0 := step_pos (b:=5) (by decide) hJ
  nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ p*‖d‖^2 by positivity)]

theorem change_error (hJ : 0 < J) (hp : p ≤ 1/16) {z d : ℂ} (hz : p*‖z‖ ≤ 1/16)
    (hd : p*‖d‖ ≤ 1) :
    ‖targetRate J (z+d) - targetRate J z - d‖ ≤
      2*p*‖d‖^2 + (4*p*‖z‖ + 2*p)*‖d‖ := by
  rw [show targetRate J (z+d) - targetRate J z - d =
      (targetRate J (z+d) - targetRate J z - slope J z * d) + (slope J z - 1)*d by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (linearization hJ hp hz hd)
    (mul_le_mul_of_nonneg_right (slope_close hJ hp hz) (norm_nonneg _))

/-- The linear terms cancel when comparing mixed rates with the rate
at a mixed displacement. -/
theorem mixing (hJ : 0 < J) (hp : p ≤ 1/16) {z d : ℂ} (hz : p*‖z‖ ≤ 1/16)
    (hd : p*‖d‖ ≤ 1) {c : ℝ} (hc : |c| ≤ 1) :
    ‖targetRate J z + (c:ℂ) * (targetRate J (z+d) - targetRate J z) -
      targetRate J (z+(c:ℂ)*d)‖ ≤ 4*p*‖d‖^2 := by
  have h0 := step_pos (b:=5) (by decide) hJ
  have hnorm : ‖(c:ℂ) * d‖ ≤ ‖d‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have he := linearization hJ hp hz ((mul_le_mul_of_nonneg_left hnorm h0.le).trans hd)
  have he' : 2*p*‖(c:ℂ)*d‖^2 ≤ 2*p*‖d‖^2 := by gcongr
  have ha := linearization hJ hp hz hd
  rw [show targetRate J z + (c:ℂ) * (targetRate J (z+d) - targetRate J z) -
    targetRate J (z+(c:ℂ)*d) =
    (c:ℂ) * (targetRate J (z+d) - targetRate J z - slope J z*d) -
    (targetRate J (z+(c:ℂ)*d) - targetRate J z - slope J z*((c:ℂ)*d)) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith [mul_le_of_le_one_left (norm_nonneg (targetRate J (z+d) - targetRate J z -
    slope J z*d)) hc]

/-- The value Z can be any complex number close enough to the target.
The error condition implies that the principal logarithm is in the
same branch as the displacement of the target. -/
theorem invert (hJ : 0 < J) (hp : p ≤ 1/16) {z Z : ℂ} (hz : p*‖z‖ ≤ 1/16)
    {E : ℝ} (hE : ‖Z - targetRate J z‖ ≤ E) (he : p*E ≤ 1/8) :
    ‖(p:ℂ)⁻¹ * Complex.log (Z / C) - z‖ ≤ 3*E := by
  have h0 := step_pos (b:=5) (by decide) hJ
  have hC := uniformValue_pos (b:=5) (by decide) hJ
  have hs := (slope_bounds hJ hp hz).1
  rw [slope_eq,scaled_norm hJ] at hs
  have ht : 0 < ‖targetRate J z‖ := by
    by_contra! h
    nlinarith
  let w := (Z - targetRate J z) / targetRate J z
  have hw : ‖w‖ ≤ 2*(p*E) := by
    unfold w
    rw [norm_div,div_le_iff₀ ht]
    have hE' := (norm_nonneg _).trans hE
    nlinarith [mul_le_mul_of_nonneg_left hs hE']
  have hw' : ‖w‖ ≤ 1/2 := by linarith
  have hx : ‖Complex.log (1+w)‖ ≤ 3*(p*E) := by
    linarith [Complex.norm_log_one_add_half_le_self hw']
  have hbranch : |((p:ℂ)*z + Complex.log (1+w)).im| < π := by
    apply lt_of_le_of_lt (Complex.abs_im_le_norm _)
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [scaled_norm hJ]
    linarith [Real.pi_gt_three]
  have ht' := norm_pos_iff.mp ht
  have h1 : 1+w ≠ 0 := by
    intro h
    have : w = -1 := by linear_combination h
    rw [this,norm_neg,norm_one] at hw'
    norm_num at hw'
  have heq : Z / C = cexp ((p:ℂ)*z + Complex.log (1+w)) := by
    rw [Complex.exp_add,Complex.exp_log h1]
    unfold w
    have hcc := Complex.ofReal_ne_zero.mpr hC.ne'
    rw [targetRate] at ht' ⊢
    field_simp
    ring
  rw [heq,Complex.log_exp (abs_lt.mp hbranch).1 (abs_lt.mp hbranch).2.le, mul_add,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr h0.ne'), add_sub_cancel_left,
    norm_mul,norm_inv,Complex.norm_of_nonneg h0.le,inv_mul_le_iff₀ h0]
  linarith

#print axioms normalization
#print axioms change_error
#print axioms mixing
#print axioms invert
end SectionSix.Rate
