import RateCalculus
import SiteWeights

/-!
# Uniform displacement estimates on the allowed ball

The numerical input is the scalar schedule from Section 5, a large
base N, J ≥ N²⁰⁰, and the displacement ball from the prescription.
The estimates track the real and imaginary parts separately.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitDensity SectionSix.Tree
open AtomicMellin (Sites rho Units₅ step step_pos)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionFive.Scale

/-- All constants and all grid estimates below are uniform over δ. -/
structure DensityInputs (S : Scale) (J : ℝ) (δ : S.Shift) : Prop where
  schedule : S.Ready
  large : S.LargeDensity
  high : (S.N:ℝ)^200 ≤ J
  shift : S.Admissible δ

namespace DensityInputs
variable {S : Scale} {J : ℝ} {δ : S.Shift} (h : S.DensityInputs J δ)
local notation "Nₛ" => (S.N:ℝ)
local notation "pₛ" => step 5 J
local notation "Hₛ" => S.prescribed S.U S.v δ
include h

lemma J_pos : 0 < J := S.J_pos h.high
lemma step_pos : 0 < pₛ := AtomicMellin.step_pos (b:=5) (by decide) h.J_pos

lemma step_small : pₛ * Nₛ^3 ≤ 1/10^8 := by
  have hh := S.step_D_two h.high
  have hl : (1:ℝ) ≤ S.D 2 := by
    have ht := (S.H_first 2).trans (S.H_range 2)
    exact_mod_cast (by omega : 1 ≤ S.D 2)
  have hn := S.real_pos
  have ha := (le_mul_of_one_le_right h.step_pos.le hl).trans hh
  refine (mul_le_mul_of_nonneg_right ha (pow_nonneg hn.le 3)).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  have hr : (10:ℝ)^8 ≤ Nₛ^187 := h.large.reserve.trans'
    (by norm_num : (10:ℝ)^8 ≤ 10^20) |>.trans
    (by rw [← Real.rpow_natCast S.N 187]; exact Real.rpow_le_rpow_of_exponent_le (by linarith [S.real_large]) (by norm_num))
  rw [one_mul,one_mul,show Nₛ^190 = Nₛ^3 * Nₛ^187 from pow_add _ 3 187]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

lemma step_square : pₛ*Nₛ^2 ≤ 1/10^8 :=
  (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [S.real_large] : 1 ≤ Nₛ) (by decide : 2 ≤ 3)) h.step_pos.le).trans
    h.step_small

lemma step_linear : pₛ*Nₛ ≤ 1/10^8 :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith [S.real_large] : 1 ≤ Nₛ)
    (by decide : (2:ℕ) ≠ 0)) h.step_pos.le).trans h.step_square

lemma step_tiny : pₛ ≤ 1/10^8 :=
  (le_mul_of_one_le_right h.step_pos.le (by linarith [S.real_large] : 1 ≤ Nₛ)).trans h.step_linear

lemma step_le : pₛ ≤ 1/16 := by linarith [h.step_tiny]

lemma early_rho {ℓ : ℕ} (hℓ : ℓ ≤ 2) : 1/2 ≤ rho 5 J ^ S.D ℓ := by
  have hd : Monotone S.D := monotone_nat_of_le_succ (fun i => by
    have ht := S.depth_gap i
    have hu := S.H_range (i+1)
    omega)
  have hl : (S.D ℓ:ℝ) ≤ S.D 2 := by exact_mod_cast hd hℓ
  have he := (mul_le_mul_of_nonneg_left hl h.step_pos.le).trans (S.step_D_two h.high)
  have ht : 2 ≤ Nₛ^190 := by
    exact le_trans (by linarith [S.real_large] : (2:ℝ)≤Nₛ)
      (le_self_pow₀ (by linarith [S.real_large]) (by decide))
  have hu := he.trans (one_div_le_one_div_of_le (by norm_num) ht)
  rw [rho,← Real.exp_nat_mul]
  exact le_trans (by linarith : (1:ℝ)/2 ≤ S.D ℓ * (-pₛ) + 1) (Real.add_one_le_exp _)

lemma mass_lower {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    (S.q ℓ:ℝ)/2 ≤ RieszDigits.mass J (S.H ℓ) S.e (S.q ℓ) := by
  have hz := RieszDigits.mass_ge h.J_pos (S.H ℓ) S.e (S.q ℓ) (S.H_first ℓ)
  rw [← S.D_eq] at hz
  nlinarith [mul_le_mul_of_nonneg_left (h.early_rho hℓ) (Nat.cast_nonneg (α:=ℝ) (S.q ℓ))]

lemma scale_lower {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    (S.q ℓ:ℝ)/16 ≤ RieszDigits.Blocks.scale J (S.H ℓ) S.e (S.q ℓ) := by
  rw [RieszDigits.Blocks.scale]
  linarith [h.mass_lower hℓ]

lemma increment_nonneg (ℓ : ℕ) : 0 ≤ S.increment ℓ := by
  match ℓ with
  | 0 => exact le_rfl
  | 1 => exact le_trans zero_le_one h.schedule.first.1
  | 2 => exact le_trans (by positivity) h.schedule.second.1
  | i+3 => exact (h.schedule.later _ (by omega)).1

lemma v_lower (ℓ : ℕ) : 1 ≤ S.v ℓ := by
  induction ℓ with
  | zero => exact h.schedule.base_one
  | succ ℓ ih =>
    rw [S.v_succ]
    exact le_add_of_le_of_nonneg ih (h.increment_nonneg _)

lemma perturb (ℓ : ℕ) (r : ZMod (S.n ℓ)) : ‖δ ℓ r‖ ≤ 1/(Nₛ * S.n ℓ) := by
  apply (h.shift ℓ r).trans
  have hn := S.real_pos
  have hm : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos _)
  have hx : 1 ≤ Nₛ := by linarith [S.real_large]
  split
  · next he =>
    subst ℓ
    rw [mul_one,n_zero,← sq]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hx (by decide))
  rw [one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hx (by decide : (12:ℕ)≠0)) hm.le)

lemma perturb_le (ℓ : ℕ) (r : ZMod (S.n ℓ)) : ‖δ ℓ r‖ ≤ 1/(S.n ℓ:ℝ) := by
  apply (h.perturb _ _).trans
  have hn := S.n_one ℓ
  exact one_div_le_one_div_of_le (by linarith)
    (le_mul_of_one_le_left (by linarith) (by linarith [S.real_large]))

lemma perturb_one (ℓ : ℕ) (r : ZMod (S.n ℓ)) : ‖δ ℓ r‖ ≤ 1 :=
  (h.perturb_le _ _).trans (one_div_le_one_div_of_le zero_lt_one (S.n_one ℓ) |>.trans_eq (by norm_num))

lemma prescribed_size (ℓ : ℕ) (r : ZMod (S.n ℓ)) : ‖Hₛ ℓ r‖ ≤ 4*Nₛ := by
  have hu := h.schedule.U_le.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith [S.real_large] : 1 ≤ Nₛ)
      (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq (Real.rpow_one _))
  have hv := (h.schedule.v_le ℓ).trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith [S.real_large] : 1 ≤ Nₛ)
      (by norm_num : (1:ℝ)/25 ≤ 1)).trans_eq (Real.rpow_one _))
  rw [prescribed]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Complex.norm_real]
  simp only [Real.norm_eq_abs,abs_of_nonpos h.schedule.U_neg.le,abs_of_nonneg (S.x_nonneg _ _),
    abs_of_nonneg (zero_le_one.trans (h.v_lower ℓ))]
  linarith [h.perturb_one ℓ r,S.x_lt ℓ r,S.real_large]

lemma branch (s : S.Signs) : (S.tree s).Branch J Hₛ := by
  intro ℓ r
  rw [abs_mul,abs_of_pos h.step_pos]
  have he := mul_le_mul_of_nonneg_left
    ((Complex.abs_im_le_norm _).trans (h.prescribed_size ℓ r)) h.step_pos.le
  linarith [h.step_linear,Real.pi_gt_three]

end DensityInputs
end SectionFive.Scale
#print axioms SectionFive.Scale.DensityInputs.mass_lower
#print axioms SectionFive.Scale.DensityInputs.prescribed_size
#print axioms SectionFive.Scale.DensityInputs.branch
