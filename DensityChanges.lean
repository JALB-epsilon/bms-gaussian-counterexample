import DensityInputs

/-!
# Sizes and phases of the prescribed increments

The displacement difference at a noninitial level differs from
−i t by at most 2/n. Linearizing the map C exp(p z) then gives the
coefficient estimate used in the sine bound. The late coefficients
also include the full depth loss ρ^(1-D).
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitDensity SectionSix.Tree
open AtomicMellin (Sites rho Units₅ step)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionFive.Scale
variable (S : Scale)

def fromParent (δ : S.Shift) : S.Shift
  | 0,_ => 0
  | ℓ+1,r => S.prescribed S.U S.v δ ℓ (S.parent ℓ r)

def gap (δ : S.Shift) : S.Shift :=
  fun ℓ r => S.prescribed S.U S.v δ ℓ r - S.fromParent δ ℓ r

def rateChange (s : S.Signs) (J : ℝ) (δ : S.Shift) :=
  S.change s J (S.prescribed S.U S.v δ)

lemma positive_change (s : S.Signs) (J : ℝ) (δ : S.Shift) (ℓ : ℕ) (r : ZMod (S.n ℓ)) :
    S.rateChange s J δ ℓ (r,true) =
    targetRate J (S.fromParent δ ℓ r + S.gap δ ℓ r) - targetRate J (S.fromParent δ ℓ r) := by
  rw [gap,add_sub_cancel]
  cases ℓ <;> rfl

lemma rateChange_flip (s : S.Signs) (J : ℝ) (δ : S.Shift) (ℓ : ℕ) (r : ZMod (S.n ℓ)) :
    S.rateChange s J δ ℓ (r,false) = conj (S.rateChange s J δ ℓ (r,true)) :=
  S.change_paired _ _ _ _ _

def exponent : ℕ → ℝ
  | 0 => 1/1000
  | 1 => 3/100
  | _ => -(39/100)
def earlyRadius (ℓ : ℕ) := 16 * (S.N:ℝ) ^ exponent ℓ

namespace DensityInputs
variable {S : Scale} {J : ℝ} {δ : S.Shift} (h : S.DensityInputs J δ)
local notation "Nₛ" => (S.N:ℝ)
local notation "pₛ" => step 5 J
local notation "Hₛ" => S.prescribed S.U S.v δ
include h

lemma parent_size (ℓ : ℕ) (i : ZMod (S.n ℓ)) : ‖S.fromParent δ ℓ i‖ ≤ 4*Nₛ := by
  cases ℓ with
  | zero => rw [fromParent,norm_zero]; positivity
  | succ ℓ => exact h.prescribed_size _ _

lemma gap_size (ℓ : ℕ) (i : ZMod (S.n ℓ)) : ‖S.gap δ ℓ i‖ ≤ 8*Nₛ :=
  (norm_sub_le _ _).trans (by linarith [h.prescribed_size ℓ i,h.parent_size ℓ i])

lemma scaled_parent (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    pₛ*‖S.fromParent δ ℓ i‖ ≤ 1/16 := by
  apply (mul_le_mul_of_nonneg_left (h.parent_size ℓ i) h.step_pos.le).trans
  linarith [h.step_linear]

lemma scaled_gap (ℓ : ℕ) (i : ZMod (S.n ℓ)) : pₛ*‖S.gap δ ℓ i‖ ≤ 1 := by
  apply (mul_le_mul_of_nonneg_left (h.gap_size ℓ i) h.step_pos.le).trans
  linarith [h.step_linear]

lemma rate_change_bound (s : S.Signs) (ℓ : ℕ) (i : ZMod (S.n ℓ) × Bool) :
    ‖S.rateChange s J δ ℓ i‖ ≤ 4*‖S.gap δ ℓ i.1‖ := by
  rcases i with ⟨i,b⟩
  have he : ‖S.rateChange s J δ ℓ (i,true)‖ ≤ 4*‖S.gap δ ℓ i‖ := by
    rw [S.positive_change]
    exact Rate.change_bound h.J_pos h.step_le (h.scaled_parent _ _) (h.scaled_gap _ _)
  cases b
  · rw [S.rateChange_flip,Complex.norm_conj]
    exact he
  exact he

lemma change_error (s : S.Signs) (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    ‖S.rateChange s J δ ℓ (i,true) - S.gap δ ℓ i‖ ≤ 1/(4*Nₛ) := by
  rw [S.positive_change]
  apply (Rate.change_error h.J_pos h.step_le (h.scaled_parent _ _) (h.scaled_gap _ _)).trans
  have hp := h.step_pos
  have hn := S.real_pos
  refine le_trans (b:=2*pₛ*(8*Nₛ)^2 + (4*pₛ*(4*Nₛ) + 2*pₛ)*(8*Nₛ)) ?_ ?_
  · gcongr <;> first | exact h.gap_size _ _ | exact h.parent_size _ _
  rw [le_div_iff₀ (by positivity)]
  linarith [h.step_small,h.step_square]

lemma gap_error {ℓ : ℕ} (hℓ : 0 < ℓ) (i : ZMod (S.n ℓ)) :
    ‖S.gap δ ℓ i + (S.increment ℓ:ℂ)*I‖ ≤ 2/(S.n ℓ:ℝ) := by
  cases ℓ with
  | zero => omega
  | succ ℓ =>
    let j := S.parent ℓ i
    have he : S.gap δ (ℓ+1) i + (S.increment (ℓ+1):ℂ)*I =
        (↑(S.x (ℓ+1) i - S.x ℓ j):ℂ) + (δ (ℓ+1) i - δ ℓ j) := by
      rw [gap,fromParent,prescribed,prescribed,S.v_succ]
      dsimp only [j]
      push_cast
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    apply (add_le_add le_rfl (norm_sub_le _ _)).trans
    rw [Complex.norm_real,Real.norm_eq_abs,S.x_parent,abs_of_nonneg (by positivity)]
    have hn : 0 < (S.n (ℓ+1):ℝ) := Nat.cast_pos.mpr (S.n_pos _)
    have hx := div_le_div_of_nonneg_right
      (show (↑(i.val%2) : ℝ) ≤ 1 by exact_mod_cast (by omega : i.val%2 ≤ 1)) hn.le
    have hy := S.real_pos
    have hl := Nat.cast_pos (α:=ℝ) |>.mpr (S.n_pos ℓ)
    have hu : ‖δ (ℓ+1) i‖ + ‖δ ℓ j‖ ≤ 1/(S.n (ℓ+1):ℝ) := by
      apply (add_le_add (h.perturb _ _) (h.perturb _ _)).trans
      rw [S.n_succ]
      push_cast
      field_simp
      linarith [S.real_large]
    exact (add_le_add hx hu).trans_eq (by ring)

lemma phase_error (s : S.Signs) {ℓ : ℕ} (hℓ : 0 < ℓ) (hu : ℓ ≤ 2)
    (i : ZMod (S.n ℓ)) :
    ‖S.rateChange s J δ ℓ (i,true) + (S.increment ℓ:ℂ)*I‖ ≤ 3/(S.n ℓ:ℝ) := by
  have hn : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos _)
  have hx := one_div_le_one_div_of_le hn (show (S.n ℓ:ℝ) ≤ 4*Nₛ by exact_mod_cast S.n_early hu)
  rw [show S.rateChange s J δ ℓ (i,true) + (S.increment ℓ:ℂ)*I =
    S.rateChange s J δ ℓ (i,true) - S.gap δ ℓ i + (S.gap δ ℓ i + (S.increment ℓ:ℂ)*I) by ring]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add ((h.change_error s ℓ i).trans hx) (h.gap_error hℓ i)).trans_eq (by ring)

lemma gap_bound {ℓ : ℕ} (hℓ : 0 < ℓ) (i : ZMod (S.n ℓ)) :
    ‖S.gap δ ℓ i‖ ≤ S.increment ℓ + 2/(S.n ℓ:ℝ) := by
  have he := norm_sub_le (S.gap δ ℓ i + (S.increment ℓ:ℂ)*I) ((S.increment ℓ:ℂ)*I)
  rw [add_sub_cancel_right,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (h.increment_nonneg ℓ)] at he
  linarith [h.gap_error hℓ i]

omit h in
lemma two_div {x y a : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (ha : -1 ≤ a) :
    2/y ≤ 2*x^a := by
  have hp : 0 < x := by linarith
  rw [div_eq_mul_inv,← Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_nonpos hp hy (by norm_num : (-1:ℝ)≤0)).trans
      (Real.rpow_le_rpow_of_exponent_le hx ha)) (by norm_num)

lemma early_gap {ℓ : ℕ} (hℓ : ℓ ≤ 2) (i : ZMod (S.n ℓ)) :
    ‖S.gap δ ℓ i‖ ≤ 4*Nₛ^(exponent ℓ) := by
  have hn : 1 ≤ Nₛ := by linarith [S.real_large]
  match ℓ with
  | 0 =>
    rw [gap,fromParent,sub_zero,prescribed,exponent]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Complex.norm_real]
    simp only [Real.norm_eq_abs,abs_of_nonpos h.schedule.U_neg.le,abs_of_nonneg (S.x_nonneg _ _),
      abs_of_nonneg (zero_le_one.trans (h.v_lower _))]
    linarith [h.schedule.base_le,h.schedule.U_le,h.perturb_one 0 i,S.x_lt 0 i,h.large.reserve]
  | 1 =>
    rw [exponent]
    have hz := two_div hn (by exact_mod_cast S.n_large 1 : Nₛ ≤ (S.n 1:ℝ))
      (by norm_num : (-1:ℝ) ≤ 3/100)
    linarith [h.gap_bound (by decide : 0 < 1) i,h.schedule.first.2,h.schedule.first.1]
  | 2 =>
    simp only [exponent]
    have hz := two_div hn (by exact_mod_cast S.n_large 2 : Nₛ ≤ (S.n 2:ℝ))
      (by norm_num : (-1:ℝ) ≤ -(39/100))
    linarith [h.gap_bound (by decide : 0 < 2) i,h.schedule.second.2,h.increment_nonneg 2]
  | _+3 => omega

lemma early_size (s : S.Signs) {ℓ : ℕ} (hℓ : ℓ ≤ 2) (i : ZMod (S.n ℓ) × Bool) :
    ‖S.rateChange s J δ ℓ i‖ ≤ S.earlyRadius ℓ := by
  rw [earlyRadius]
  linarith [h.rate_change_bound s ℓ i,h.early_gap hℓ i.1]

lemma late_gap {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : ZMod (S.n ℓ)) :
    ‖S.gap δ ℓ i‖ ≤ 4*(S.n ℓ:ℝ)^(-(79/100):ℝ) := by
  have hz := two_div (S.n_one ℓ) le_rfl (by norm_num : (-1:ℝ) ≤ -(79/100))
  linarith [h.gap_bound (by omega : 0 < ℓ) i,(h.schedule.later ℓ hℓ).2,h.increment_nonneg ℓ]

lemma late_size (s : S.Signs) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : ZMod (S.n ℓ) × Bool) :
    ‖S.rateChange s J δ ℓ i / (↑(rho 5 J ^ (S.H ℓ-1)):ℂ)‖ ≤ S.lateRadius ℓ := by
  have hp := ReturnBridge.rho_pos J
  have hn : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos ℓ)
  have hρ := pow_le_pow_of_le_one hp.le (ReturnBridge.rho_lt h.J_pos).le
    (show S.H ℓ-1 ≤ S.D ℓ+2 by have := S.H_range ℓ; omega)
  have hu := (inv_anti₀ (pow_pos hp _) hρ).trans (S.rho_loss h.high ℓ)
  have hs : ‖S.rateChange s J δ ℓ i‖ ≤ 16*(S.n ℓ:ℝ)^(-(79/100):ℝ) := by
    linarith [h.rate_change_bound s ℓ i,h.late_gap hℓ i.1]
  rw [norm_div,Complex.norm_of_nonneg (pow_pos hp _).le,div_eq_mul_inv]
  refine (mul_le_mul hs hu (by positivity) (by positivity)).trans_eq ?_
  rw [lateRadius,mul_assoc,← Real.rpow_add hn]
  norm_num

#print axioms phase_error
#print axioms early_size
#print axioms late_size
end DensityInputs
end SectionFive.Scale
