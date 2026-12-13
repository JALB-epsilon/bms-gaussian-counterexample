import SiteWeights

/-!
# Exact weight ratios and elementary bounds on the level scales

An elementary inverse-square estimate controls Wstar. The common phase
and translation are explicit. Successive weights have the exact ratio
exp(−loss), and the phase increment cancels that loss at frequency k.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


lemma Wstar_mass : Summable (fun m : Sites 5 => 1 / (m.val:ℝ)^2) ∧ Wstar ≤ 30 := by
  have hh (m : Sites 5) : 1 ≤ |(m.val:ℝ)| := by
    have hne : m.val ≠ 0 := by
      intro he
      exact m.property (he ▸ dvd_zero 5)
    have hp := abs_pos.mpr hne
    exact_mod_cast (show 1 ≤ |m.val| by omega)
  simpa only [one_mul,div_one,Wstar] using SectionSix.inverseSquare_tail (fun m : Sites 5 => (m.val:ℝ))
    Subtype.val Subtype.val_injective (P := 1) (a := 1) zero_lt_one zero_lt_one
    (fun m => by linarith [hh m]) (fun m => by linarith [hh m]) hh

lemma Wstar_one : 1 ≤ Wstar := by
  have h := Wstar_mass.1.le_tsum (⟨1,by decide⟩ : Sites 5) (fun i _ => by positivity)
  simpa [Wstar] using h

lemma k_pos (ℓ : ℕ) : 0 < S.k ℓ :=
  div_pos (Nat.cast_pos.mpr (S.n_pos _)) (by norm_num)

lemma W_pos (ℓ : ℕ) : 0 < S.W ℓ := by
  have := S.M_pos ℓ
  have : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos _)
  unfold W
  positivity

lemma M_zero : S.M 0 = 5^S.d := by simp [M,S.depth_zero]

lemma log_five_lower : 1/2 ≤ Real.log 5 :=
  log_two_lower.trans (Real.log_le_log (by norm_num) (by norm_num))

lemma log_large : 3 ≤ Real.log S.N := by
  have hh := Real.log_le_log (by positivity : (0:ℝ)<2^6)
    (by norm_num; exact S.large : (2:ℝ)^6 ≤ S.N)
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  linarith [log_two_lower]

lemma log_five_le : Real.log 5 ≤ Real.log S.N :=
  Real.log_le_log (by norm_num) (by linarith [S.real_large])

lemma U_exp : Real.exp (-(2 * Real.log 5) * S.U) = Wstar * S.M 0 ^ 2 / (2*S.N) := by
  have hw : 0 < Wstar := by linarith [Wstar_one]
  have hM := S.M_pos 0
  have hN := S.real_pos
  have hp : 0 < Real.log 5 := Real.log_pos (by norm_num)
  unfold U
  rw [neg_mul, mul_div_cancel₀ _ (by positivity),neg_neg,Real.exp_log (by positivity)]

lemma W_zero : S.W 0 = Wstar / 2 := by
  have hm := S.M_pos 0
  have hn := S.real_pos
  rw [W,S.n_zero,S.U_exp]
  field_simp

lemma U_bound : S.U < 0 ∧ -S.U ≤ 5000 * Real.log S.N := by
  have ht := S.real_pos
  have hp := S.log_pos
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h5 := log_five_lower
  have hW : 0 ≤ Real.log Wstar := Real.log_nonneg Wstar_one
  have hW' : Real.log Wstar ≤ Real.log S.N :=
    Real.log_le_log (by linarith [Wstar_one])
      (Wstar_mass.2.trans (by linarith [S.real_large]))
  have h := S.digit_bounds 2000
  change 2000*Real.log S.N ≤ (S.d:ℝ)*Real.log 5 ∧
    (S.d:ℝ)*Real.log 5 < 2000*Real.log S.N + Real.log 5 at h
  have hU := congrArg Real.log S.U_exp
  have hM := S.M_pos 0
  have hw : 0 < Wstar := by linarith [Wstar_one]
  rw [Real.log_exp,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by linarith [Wstar_one]) (by have := S.M_pos 0; positivity),Real.log_pow,
    S.M_zero,Real.log_pow,Real.log_mul (by norm_num) ht.ne',Nat.cast_ofNat] at hU
  have h2' : Real.log 2 ≤ Real.log S.N :=
    Real.log_le_log (by norm_num) (by linarith [S.real_large])
  have hneg : S.U < 0 := by
    by_contra! hn
    nlinarith
  exact ⟨hneg,by nlinarith [S.log_five_le]⟩

lemma base_bound : |S.vBase - (Real.log S.N)^2| ≤ π / (2*Real.log 5) := by
  have h5 := Real.log_pos (by norm_num : (1:ℝ)<5)
  have hπ := Real.pi_pos
  have hf : (S.phaseIndex:ℝ) ≤ (Real.log S.N)^2*Real.log 5/π :=
    Nat.floor_le (by positivity)
  have hf' : (Real.log S.N)^2*Real.log 5/π < (S.phaseIndex:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have h1 := (le_div_iff₀ hπ).mp hf
  have h2 := (div_lt_iff₀ hπ).mp hf'
  rw [vBase,div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < 2*Real.log 5)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)

lemma base_square : |S.vBase - (Real.log S.N)^2| ≤ 4 := by
  refine S.base_bound.trans ((div_le_iff₀ (by linarith [log_five_lower])).mpr ?_)
  linarith [log_five_lower,Real.pi_lt_four]

lemma base_one : 1 ≤ S.v 0 := by
  rw [S.v_zero]
  nlinarith [(abs_le.mp S.base_square).1,S.log_large]

lemma base_odd : 2*Real.log 5 * S.v 0 = (2*(S.phaseIndex:ℝ) + 1)*π := by
  rw [S.v_zero,vBase,mul_div_cancel₀ _ (by linarith [log_five_lower])]

lemma W_succ (ℓ : ℕ) : S.W (ℓ+1) = S.W ℓ * Real.exp (-S.loss ℓ) := by
  have hM := S.M_pos ℓ
  have he : Real.exp (-S.loss ℓ) = 2 / ((5:ℝ)^S.jump ℓ)^2 := by
    rw [loss,neg_sub,Real.exp_sub,Real.exp_log (by norm_num),
      show 2 * (S.jump ℓ:ℝ) * Real.log 5 = (↑(2:ℕ):ℝ)*((S.jump ℓ:ℝ)*Real.log 5) by
        push_cast; ring,
      Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [he,W,W,S.M_ratio,S.n_succ,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

lemma loss_eq (ℓ : ℕ) : Real.log (S.W ℓ / S.W (ℓ+1)) = S.loss ℓ := by
  rw [S.W_succ, ← div_div, div_self (S.W_pos ℓ).ne',
    one_div,← Real.exp_neg,neg_neg,Real.log_exp]


def qExponent : ℕ → ℝ
  | 0 => 51 / 50
  | 1 => 3 / 5
  | 2 => 1 / 5
  | _+3 => 0

lemma q_exponents (ℓ : ℕ) : 0 ≤ qExponent ℓ ∧ qExponent ℓ ≤ 51/50 := by
  match ℓ with
  | 0 | 1 | 2 | _+3 => norm_num [qExponent]

lemma q_bounds (ℓ : ℕ) : (S.N:ℝ)^qExponent ℓ ≤ S.q ℓ ∧
    (S.q ℓ:ℝ) ≤ 2 * (S.N:ℝ)^qExponent ℓ := by
  have hq : S.q ℓ = ⌈(S.N:ℝ)^qExponent ℓ⌉₊ := by
    match ℓ with
    | 0 | 1 | 2 => rfl
    | _+3 => simp [qExponent,q]
  have he : 1 ≤ (S.N:ℝ)^qExponent ℓ :=
    Real.one_le_rpow (by linarith [S.real_large]) (q_exponents ℓ).1
  rw [hq]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩

lemma loss_bounds (ℓ : ℕ) :
    (7900 + 40 * (S.q ℓ:ℝ)) * Real.log S.N ≤ S.loss ℓ ∧
    S.loss ℓ ≤ 9000 * (S.q ℓ:ℝ) * Real.log S.N := by
  have hd := S.digit_bounds 2000
  have he := S.digit_bounds 20
  change 2000 * Real.log S.N ≤ (S.d:ℝ) * Real.log 5 ∧
    (S.d:ℝ) * Real.log 5 < 2000 * Real.log S.N + Real.log 5 at hd
  change 20 * Real.log S.N ≤ (S.e:ℝ) * Real.log 5 ∧
    (S.e:ℝ) * Real.log 5 < 20 * Real.log S.N + Real.log 5 at he
  have hq : 1 ≤ (S.q ℓ:ℝ) := by exact_mod_cast S.q_pos ℓ
  have h2 : Real.log 2 ≤ Real.log S.N :=
    Real.log_le_log (by norm_num) (by linarith [S.real_large])
  have hp := S.log_pos
  have h5 := S.log_five_le
  have h2' := log_two_lower
  have hq' := sub_nonneg.mpr hq
  have he' : (S.e:ℝ)*Real.log 5 ≤ 21*Real.log S.N := by linarith
  have h1 := mul_le_mul_of_nonneg_left he.1 hq'
  have h3 := mul_le_mul_of_nonneg_left he' hq'
  have h4 := mul_nonneg hq' hp.le
  rw [loss,jump,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (S.q_pos ℓ),
    Nat.cast_one,Nat.cast_ofNat]
  constructor <;> linarith

theorem loss_lower (ℓ : ℕ) : 7900 * Real.log S.N ≤ S.loss ℓ := by
  have := S.log_pos
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (by positivity)) this.le) (S.loss_bounds ℓ).1

lemma loss_pos (ℓ : ℕ) : 0 < S.loss ℓ :=
  lt_of_lt_of_le (mul_pos (by norm_num) S.log_pos) (S.loss_lower ℓ)

lemma inc_pos (ℓ : ℕ) : 0 < S.increment (ℓ+1) := by
  rw [increment]
  exact div_pos (S.loss_pos _) (mul_pos (mul_pos two_pos Real.pi_pos) (S.k_pos _))

lemma v_increases : StrictMono S.v := strictMono_nat_of_lt_succ fun ℓ => by
  rw [S.v_succ]
  exact lt_add_of_pos_right _ (S.inc_pos _)

lemma v_one (ℓ : ℕ) : 1 ≤ S.v ℓ :=
  S.base_one.trans (S.v_increases.monotone (Nat.zero_le _))

lemma v_pos (ℓ : ℕ) : 0 < S.v ℓ := zero_lt_one.trans_le (S.v_one _)

lemma inc_eq (ℓ : ℕ) :
    S.increment (ℓ+1) * (S.n ℓ:ℝ) = 32 / π * S.loss ℓ := by
  have hn : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos ℓ)
  rw [increment,k]
  field_simp
  ring

lemma inc_bounds (ℓ : ℕ) :
    (S.N:ℝ)^qExponent ℓ * Real.log S.N ≤ S.increment (ℓ+1) * (S.n ℓ:ℝ) ∧
    S.increment (ℓ+1) * (S.n ℓ:ℝ) ≤ 200000 * (S.N:ℝ)^qExponent ℓ * Real.log S.N := by
  have hπ : 1 ≤ (32:ℝ) / π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hπ' : (32:ℝ) / π ≤ 11 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hp := S.log_pos
  have h0 := S.loss_pos ℓ
  have h1 := mul_le_mul_of_nonneg_right (S.q_bounds ℓ).1 hp.le
  have h2 := mul_le_mul_of_nonneg_right (S.q_bounds ℓ).2 hp.le
  have hq := mul_nonneg (Nat.cast_nonneg (α := ℝ) (S.q ℓ)) hp.le
  have he := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg S.N) (qExponent ℓ)) hp.le
  rw [S.inc_eq]
  constructor
  · linarith [(S.loss_bounds ℓ).1,mul_le_mul_of_nonneg_right hπ h0.le]
  · linarith [(S.loss_bounds ℓ).2,mul_le_mul_of_nonneg_right hπ' h0.le]

lemma W_half (ℓ : ℕ) : S.W (ℓ+1) ≤ S.W ℓ * (1/2) := by
  rw [S.W_succ,Real.exp_neg,one_div]
  apply mul_le_mul_of_nonneg_left _ (S.W_pos ℓ).le
  rw [← one_div,← one_div (2:ℝ)]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Real.add_one_le_exp (S.loss ℓ),S.loss_lower ℓ,S.log_large]

theorem W_summable : Summable S.W := by
  refine Summable.of_nonneg_of_le (fun ℓ => (S.W_pos ℓ).le) ?_
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (S.W 0))
  intro ℓ
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    simpa only [pow_succ,mul_assoc] using (S.W_half ℓ).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))

end SectionFive.Scale
