import EnvelopePeak
import SiteSymbolIdentity
import Bilateral

/-!
# The constant harmonic of the grid model

Both signs at level zero have phase −1 by construction. Their sum
cancels the exterior reference mass Wstar exactly. The higher levels
are summable and cost at most 60/N^100 after normalization.
-/

open Set Filter Real
open SectionSeven
open SectionNine (dyad Window Profile Symbol ScaledAt)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


lemma phaseRatio_signed (v : ℕ → ℝ) (ℓ : ℕ) (τ : Bool) :
    phaseRatio v ℓ τ = SignedGrid.phase (if τ then a*v ℓ else -(a*v ℓ)) := by
  cases τ <;> simp [phaseRatio,SignedGrid.phase,SectionNine.sign]

lemma phase_first (τ : Bool) : phaseRatio S.v 0 τ = -1 := by
  have he : SignedGrid.phase (a * S.v 0) = -1 := by
    rw [SignedGrid.phase,a,S.base_odd]
    have he' : ((↑((2*(S.phaseIndex:ℝ)+1)*π):ℂ)*Complex.I) =
        (S.phaseIndex:ℂ)*(2*(π:ℂ)*Complex.I) + (π:ℂ)*Complex.I := by
      push_cast
      ring
    rw [he',Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,Complex.exp_pi_mul_I,one_mul]
  rw [phaseRatio_signed]
  cases τ
  · simp only [Bool.false_eq_true,if_false,SignedGrid.phase_conj,he,map_neg,map_one]
  exact he

lemma P_zero (ℓ : ℕ) (τ : Bool) :
    P S.W S.v ℓ τ 0 = (S.W ℓ:ℂ) / (envelope S.W S.v 0:ℂ) := by
  simp [P,branch]

lemma envelope_zero_ge : 1 ≤ envelope S.W S.v 0 := by
  have hh := (S.envelope_summable 0).le_tsum 0
    (fun j _ => Finset.sum_nonneg (fun τ _ => (S.branch_pos j τ 0).le))
  refine le_trans ?_ hh
  simp only [Fintype.sum_bool,branch,mul_zero,Real.exp_zero,mul_one,S.W_zero]
  linarith [Wstar_one]

lemma envelope_zero_le : envelope S.W S.v 0 ≤ 60 := by
  have h (ℓ : ℕ) : S.W ℓ ≤ 15 * (1/2:ℝ)^ℓ := by
    induction ℓ with
    | zero => rw [S.W_zero,pow_zero]; linarith [Wstar_mass.2]
    | succ ℓ ih =>
      rw [pow_succ,←mul_assoc]
      exact (S.W_half ℓ).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left 30
  apply le_trans _ (hgeom.tsum_eq.trans_le (by norm_num))
  refine (S.envelope_summable 0).tsum_le_tsum ?_ hgeom.summable
  intro ℓ
  simp only [Fintype.sum_bool,branch,mul_zero,Real.exp_zero,mul_one]
  linarith [h ℓ]

lemma W_first_tail : S.W 1 ≤ 15 / (S.N:ℝ)^100 := by
  have hL : S.loss 0 / 4 ≤ S.loss 0 := by linarith [S.loss_pos 0]
  have he : Real.exp (-S.loss 0) ≤ 1/(S.N:ℝ)^100 :=
    ((Real.exp_le_exp.mpr (neg_le_neg hL)).trans (S.loss_quarter 0)).trans
      (one_div_le_one_div_of_le (pow_pos S.real_pos _) (pow_le_pow_right₀ S.N_one (by decide)))
  rw [S.W_succ,S.W_zero,show 15 / (S.N:ℝ)^100 = 15*(1/(S.N:ℝ)^100) by ring]
  exact mul_le_mul (by linarith [Wstar_mass.2]) he (Real.exp_pos _).le (by norm_num)

lemma W_tail (ℓ : ℕ) : S.W (ℓ+1) ≤ (15 / (S.N:ℝ)^100) * (1/2)^ℓ := by
  induction ℓ with
  | zero => simpa using S.W_first_tail
  | succ ℓ ih =>
    rw [pow_succ (1/2:ℝ),←mul_assoc]
    exact (S.W_half _).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

lemma zero_level :
    (∑ τ : Bool, phaseRatio S.v 0 τ * P S.W S.v 0 τ 0) =
      -(Wstar:ℂ) / (envelope S.W S.v 0:ℂ) := by
  simp only [Fintype.sum_bool,S.phase_first,S.P_zero,S.W_zero]
  push_cast
  ring

lemma zero_level_norm (ℓ : ℕ) :
    ‖∑ τ : Bool, phaseRatio S.v ℓ τ * P S.W S.v ℓ τ 0‖ ≤ 2*S.W ℓ := by
  have h (τ : Bool) : ‖phaseRatio S.v ℓ τ * P S.W S.v ℓ τ 0‖ ≤ S.W ℓ := by
    rw [norm_mul,phaseRatio_norm,one_mul,S.P_zero,norm_div,
      Complex.norm_of_nonneg (S.W_pos _).le,Complex.norm_of_nonneg (S.envelope_pos _).le]
    exact div_le_self (S.W_pos _).le S.envelope_zero_ge
  rw [Fintype.sum_bool]
  exact (norm_add_le _ _).trans (by linarith [h true,h false])

theorem zero_mode_summable :
    Summable (fun ℓ => ∑ τ : Bool, phaseRatio S.v ℓ τ * P S.W S.v ℓ τ 0) :=
  Summable.of_norm_bounded (S.W_summable.mul_left 2) S.zero_level_norm

/-- The normalized constant term in the integer-frequency estimate. -/
theorem zero_mode :
    ‖(∑' ℓ, ∑ τ : Bool, phaseRatio S.v ℓ τ * P S.W S.v ℓ τ 0) +
      (Wstar:ℂ) / (envelope S.W S.v 0:ℂ)‖ ≤ 60 / (S.N:ℝ)^100 := by
  rw [S.zero_mode_summable.tsum_eq_zero_add,S.zero_level,neg_div,
    add_right_comm,neg_add_cancel,zero_add]
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (30/(S.N:ℝ)^100)
  have hb (ℓ : ℕ) :
      ‖∑ τ : Bool, phaseRatio S.v (ℓ+1) τ * P S.W S.v (ℓ+1) τ 0‖ ≤
        (30/(S.N:ℝ)^100) * (1/2)^ℓ :=
    (S.zero_level_norm (ℓ+1)).trans
      ((mul_le_mul_of_nonneg_left (S.W_tail ℓ) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hg.summable
  apply (norm_tsum_le_tsum_norm hs).trans
  exact (hs.tsum_le_tsum hb hg.summable).trans_eq (hg.tsum_eq.trans (by ring))

end SectionFive.Scale
