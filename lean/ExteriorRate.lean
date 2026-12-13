import AnchorIdentity
import EnvelopeDerivatives
import DiscreteBall

/-!
# Pointwise exterior estimates

For units outside every class the displacement has norm at most three.
The first level of the envelope then forces exponential decay at every
nonzero integer. At zero the low frequencies retain their exact masses.
-/
open Set Real Complex Filter MeasureTheory
open SectionNine UnitDensity
open SectionFive (Scale)
open AtomicMellin (Sites rho Units₅ step padicZ displacement siteWeight)
open scoped AtomicMellin Topology ComplexConjugate ContDiff
noncomputable section
namespace SectionFive.Scale
lemma Wstar_eq (S : Scale) : Wstar = 2*S.W 0 := by rw [S.W_zero]; ring
end SectionFive.Scale

namespace SectionSeven
variable {S : Scale} {s : S.Signs} {J : ℝ} {δ : S.Shift}

open Classical in
/-- Sum over the complement of the union of outer classes. -/
def outsideSum (S : Scale) (s : S.Signs) (J : ℝ) (δ : S.Shift) : IntegerBands.Seq := fun k =>
  ∑' m, if owner (S.tree s) m = none then
    outside (S.eta s J δ) J S.U (envelope S.W S.v) m k else 0

namespace ExteriorRate

def w (m : Sites 5) := 1 / (m.val:ℝ)^2
def gain (S : Scale) := 2*π*(S.v 0 - 3)
def magnitude := 2 * Real.exp (3*a)

lemma w_nonneg (m : Sites 5) : 0 ≤ w m := by unfold w; positivity

lemma w_norm (m : Sites 5) : ‖siteWeight m‖ = w m :=
  Complex.norm_of_nonneg (w_nonneg m)

lemma w_sum : Summable w ∧ (∑' m, w m) ≤ 30 := Scale.Wstar_mass

lemma magnitude_pos : 0 < magnitude := by unfold magnitude; positivity

lemma a_nonneg : 0 ≤ a := by unfold a; exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))

lemma log_lower (h : S.LargeDensity) : 500 ≤ Real.log S.N := by
  have hp := S.real_pos
  have hr : 2 ≤ (S.N:ℝ)^(1/1000:ℝ) := le_trans (by norm_num) h.reserve
  have ht := Real.log_le_log (by norm_num : (0:ℝ)<2) hr
  rw [Real.log_rpow hp] at ht
  linarith [Scale.log_two_lower]

lemma gain_lower (h : S.DensityInputs J δ) : 100*Real.log S.N + 26 ≤ gain S := by
  have he := abs_le.mp S.base_square
  rw [gain,S.v_zero]
  have hh : 100*Real.log S.N + 26 ≤ S.vBase - 3 := by nlinarith [log_lower h.large]
  exact hh.trans (le_mul_of_one_le_left (by linarith [S.log_pos]) (by linarith [Real.pi_gt_three]))

lemma gain_large (h : S.DensityInputs J δ) : 26 ≤ gain S := by
  linarith [gain_lower h,S.log_pos]

lemma relative_bound (S : Scale) {z : ℂ} (hz : ‖z‖ ≤ 3) (x : ℝ) :
    Real.exp ((affine x*z).re) / envelope S.W S.v x ≤
      magnitude * Real.exp (-(gain S * |x|)) := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hi := (Complex.abs_im_le_norm z).trans hz
  have he : (affine x*z).re ≤ 3*a + 2*π*3*|x| := by
    rw [affine_re]
    have ht : -(x*z.im) ≤ |x| * 3 := (neg_le_abs (x*z.im)).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hi (abs_nonneg _))
    linarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hr.1 a_nonneg]
  rw [div_le_iff₀ (S.envelope_pos x)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (S.envelope_lower x)
    (mul_nonneg magnitude_pos.le (Real.exp_pos _).le))
  unfold magnitude gain
  rw [show 2 * Real.exp (3*a) * Real.exp (-(2*π*(S.v 0-3)*|x|)) *
      (1/2 * Real.exp (2*π*S.v 0*|x|)) =
    Real.exp (3*a) * Real.exp (-(2*π*(S.v 0-3)*|x|)) * Real.exp (2*π*S.v 0*|x|) by ring,
    ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma point_bound (h : S.DensityInputs J δ) (hs : S.Balanced s) {m : Sites 5}
    (hm : owner (S.tree s) m = none) (x : ℝ) :
    ‖outside (S.eta s J δ) J S.U (envelope S.W S.v) m x‖ ≤
      w m * (magnitude * Real.exp (-(gain S * |x|))) := by
  have hz := h.exterior hs ((owner_none _ _).mp hm)
  rw [outside,norm_mul,norm_div,Complex.norm_of_nonneg (S.envelope_pos x).le,
    ContinuousMellin.twist,Complex.norm_exp_ofReal_mul_I]
  change 1 / envelope S.W S.v x * ‖siteWeight m * cexp (ContinuousMellin.s J (step 5 J) x *
    S.displacementAt s J δ m)‖ ≤ _
  rw [affine_eq h.J_pos,norm_mul,w_norm,Complex.norm_exp,
    show ∀ w v b : ℝ, 1 / b * (w * v) = w*(v/b) from fun _ _ _ => by ring]
  exact mul_le_mul_of_nonneg_left (relative_bound S hz x) (w_nonneg m)

lemma nonzero_decay (h : S.DensityInputs J δ) {k : ℤ} (hk : k ≠ 0) :
    Real.exp (-(gain S * |(k:ℝ)|)) ≤ 1/(S.N:ℝ)^100 * decay k := by
  have hp := S.real_pos
  have hr : 1 ≤ |(k:ℝ)| := by
    have hpos := abs_pos.mpr hk
    exact_mod_cast (show 1 ≤ |k| by omega)
  have hh : 100*Real.log S.N + 2*|(k:ℝ)| ≤ gain S * |(k:ℝ)| := by
    have ht := mul_le_mul_of_nonneg_left hr S.log_pos.le
    linarith [mul_le_mul_of_nonneg_right (gain_lower h) (abs_nonneg (k:ℝ))]
  have he : (1+|(k:ℝ)|)^2 ≤ Real.exp (2*|(k:ℝ)|) := by
    rw [show 2*|(k:ℝ)| = ((2:ℕ):ℝ)*|(k:ℝ)| by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |(k:ℝ)|]) _
  have hb : Real.exp (100*Real.log S.N) = (S.N:ℝ)^100 := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hp,mul_comm]
    norm_num
  rw [decay,Real.exp_neg,← one_div,one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply le_trans _ (Real.exp_le_exp.mpr hh)
  rw [Real.exp_add,hb]
  exact mul_le_mul_of_nonneg_left he (by positivity)

lemma band_decay (h : S.DensityInputs J δ) {k : ℕ} {x : ℝ} (hx : x ∈ Window k) :
    Real.exp (-(gain S * |x|)) ≤ 1/(dyad k)^13 := by
  have hp := dyad_pos k
  rw [Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  rcases hx.2 with hk|hx
  · subst k
    simp only [dyad,pow_zero,one_pow]
    exact Real.one_le_exp (mul_nonneg (by linarith [gain_large h]) (abs_nonneg _))
  have ht : 13*dyad k ≤ gain S*|x| := by
    linarith [mul_le_mul_of_nonneg_right (gain_large h) (abs_nonneg x)]
  apply le_trans _ (Real.exp_le_exp.mpr ht)
  rw [show 13*dyad k = ((13:ℕ):ℝ)*dyad k by norm_num,Real.exp_nat_mul]
  exact pow_le_pow_left₀ hp.le (by linarith [Real.add_one_le_exp (dyad k)]) _

#print axioms point_bound
#print axioms nonzero_decay
#print axioms band_decay
end ExteriorRate
end SectionSeven
