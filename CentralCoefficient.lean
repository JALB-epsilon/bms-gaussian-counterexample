import CentralBranch
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The beta integral in the central profile

The analytic branch is constructed with a positive kernel integral.
Euler's beta identity identifies its first coefficient with a_J in
Section 3.1. The same coefficient gives the derivative of the inverse.
-/

open MeasureTheory Real Set
open scoped Topology
noncomputable section
namespace AbsoluteMoment.Atomic.Central

private lemma half_beta {J : ℝ} (hJ : 0 < J) :
    (∫ r in Ioo (0:ℝ) 1, (1-r)^(J-1) * √r) =
      Real.Gamma (3/2) * Real.Gamma J / Real.Gamma (J + 3/2) := by
  have hb : ((∫ r in Ioo (0:ℝ) 1, (1-r)^(J-1) * √r : ℝ) : ℂ) =
      Complex.betaIntegral ((3/2:ℝ) : ℂ) (J:ℂ) := by
    rw [← integral_complex_ofReal, Complex.betaIntegral,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [mul_comm, Real.sqrt_eq_rpow, Complex.ofReal_mul,
      Complex.ofReal_cpow hx.1.le,Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le),
      Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_one,
      show (((1 / 2 : ℝ) : ℂ)) = ((3 / 2 : ℝ) : ℂ) - 1 by norm_num]
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by simpa using hJ),
    ← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,
    add_comm (3/2:ℝ)] at hb
  exact Complex.ofReal_injective (by rwa [Complex.ofReal_div,Complex.ofReal_mul])

/-- The zeroth kernel moment is the explicit constant a_J. -/
theorem moments_zero_eq {J : ℝ} (hJ : 0 < J) :
    moments J 0 = 2 * Real.Gamma (3/2) / Real.Gamma (J + 3/2) := by
  simp only [moments,kernel,pow_zero,mul_one,mul_assoc]
  rw [integral_const_mul, half_beta hJ]
  have hh := (Real.Gamma_pos_of_pos hJ).ne'
  have hg := (Real.Gamma_pos_of_pos (show 0 < J + 3/2 by positivity)).ne'
  field_simp

/-- Derivative of the analytic solution of the normalized Volterra equation. -/
theorem H_deriv_gamma {J : ℝ} (hJ : 1 ≤ J) :
    HasDerivAt (H J) (-(2 * Real.Gamma (3/2) / Real.Gamma (J + 3/2))) 0 := by
  rw [← moments_zero_eq (zero_lt_one.trans_le hJ)]
  exact H_deriv hJ

/-- The local inverse has derivative 2a_J. -/
theorem Branch.tangent_gamma {J : ℝ} {p : ℕ} {D : ℝ → ℝ} {R : ℝ}
    (h : Branch J p D R) (hJ : 0 < J) :
    HasDerivAt D (2 * (2 * Real.Gamma (3/2) / Real.Gamma (J + 3/2))) 0 := by
  rw [← moments_zero_eq hJ]
  exact h.tangent

end AbsoluteMoment.Atomic.Central
