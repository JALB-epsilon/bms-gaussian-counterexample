import DensityChanges

/-!
# Quantitative verification of the product factors

The powers 1.02, .6 and .2 in the number of factors dominate the
respective costs. The response error at level two carries an extra
factor N^(-.4), so it is small even relative to that level's phase gap.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitDensity SectionSix.Tree RieszDigits
open AtomicMellin (Sites rho Units₅ step)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionFive.Scale

def densityQExponent : ℕ → ℝ
  | 0 => 51/50
  | 1 => 3/5
  | _+2 => 1/5

def densityMargin (ℓ : ℕ) : ℝ := if ℓ = 2 then -(2/5) else 0

variable (S : Scale)

def earlyError (ℓ : ℕ) := (S.N:ℝ) ^ densityMargin ℓ / 100

lemma densityQ_lower {ℓ : ℕ} (hℓ : ℓ ≤ 2) : (S.N:ℝ)^densityQExponent ℓ ≤ S.q ℓ := by
  interval_cases ℓ <;> exact Nat.le_ceil _

lemma earlyError_pos (ℓ : ℕ) : 0 < S.earlyError ℓ :=
  div_pos (Real.rpow_pos_of_pos S.real_pos _) (by norm_num)

lemma earlyError_le (ℓ : ℕ) : S.earlyError ℓ ≤ 1/100 := by
  exact div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [S.real_large] : (1:ℝ)≤S.N) (show densityMargin ℓ ≤ 0 by
      unfold densityMargin; split <;> norm_num)) (by norm_num)

namespace DensityInputs
variable {S : Scale} {J : ℝ} {δ : S.Shift} (h : S.DensityInputs J δ)
local notation "Nₛ" => (S.N:ℝ)
local notation "zₛ" ℓ:max => Blocks.scale J (S.H ℓ) S.e (S.q ℓ)
include h

lemma earlyError_gap {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    S.earlyError ℓ ≤ (if ℓ=0 then S.v 0 else S.increment ℓ) / 100 := by
  unfold earlyError
  apply div_le_div_of_nonneg_right _ (by norm_num)
  interval_cases ℓ
  · simpa [densityMargin] using h.schedule.base_one
  · simpa [densityMargin] using h.schedule.first.1
  simpa [densityMargin] using h.schedule.second.1

lemma earlyError_bound {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    (S.earlyRadius ℓ)^2 / zₛ ℓ ≤ S.earlyError ℓ := by
  have ha : 1/1000 + exponent ℓ*2 ≤ densityQExponent ℓ + densityMargin ℓ := by
    interval_cases ℓ <;> norm_num [exponent,densityQExponent,densityMargin]
  have hz := Blocks.scale_pos J (S.H ℓ) S.e (S.q_pos ℓ)
  have hn := S.real_pos
  have hh := h.large.absorb (C:=409600) le_rfl (by norm_num) ha
  rw [Real.rpow_add hn] at hh
  have hs := (S.densityQ_lower hℓ).trans (by linarith [h.scale_lower hℓ] : (S.q ℓ:ℝ) ≤ 16*zₛ ℓ)
  have he := hh.trans (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hn.le _))
  rw [earlyRadius,earlyError,div_le_div_iff₀ hz (by norm_num),mul_pow,
    ← Real.rpow_mul_natCast hn.le]
  push_cast
  linarith

lemma lower_multiplier {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    (1/4) / mass J (S.H ℓ) S.e (S.q ℓ) ≤ 1 / Nₛ^(1/1000:ℝ) := by
  have hm := mass_pos J (S.H ℓ) S.e (S.q_pos ℓ)
  have ha : 1/1000 ≤ densityQExponent ℓ := by interval_cases ℓ <;> norm_num [densityQExponent]
  have hn := S.real_pos
  have hx := (Real.rpow_le_rpow_of_exponent_le (by linarith [S.real_large] : 1 ≤ Nₛ) ha).trans
    (S.densityQ_lower hℓ)
  rw [div_le_div_iff₀ hm (by positivity)]
  linarith [h.mass_lower hℓ]

lemma radius_le {ℓ : ℕ} (hℓ : ℓ ≤ 2) : S.earlyRadius ℓ ≤ zₛ ℓ := by
  have ha : 1/1000 + exponent ℓ ≤ densityQExponent ℓ := by
    interval_cases ℓ <;> norm_num [densityQExponent,exponent]
  have hh := (h.large.absorb (C:=256) le_rfl (by norm_num) ha).trans (S.densityQ_lower hℓ)
  rw [earlyRadius]
  linarith [h.scale_lower hℓ]

lemma initial_factor : 2 * ((S.n 0:ℝ) * S.earlyRadius 0) ≤ zₛ 0 := by
  have hh := (h.large.absorb (C:=512) le_rfl (by norm_num)
    (by norm_num [densityQExponent,exponent] : 1/1000 + (1 + exponent 0) ≤ densityQExponent 0)).trans
    (S.densityQ_lower (by decide : 0 ≤ 2))
  rw [Real.rpow_add S.real_pos,Real.rpow_one] at hh
  rw [earlyRadius,n_zero]
  linarith [h.scale_lower (by decide : 0 ≤ 2)]

lemma sine_power : Real.sqrt (Nₛ * Real.log S.N) ≤ Nₛ^(501/1000:ℝ) := by
  have hn := S.real_pos
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h.large.logarithm hn.le)).trans ?_
  rw [Real.sqrt_eq_rpow]
  have he : Nₛ * Nₛ^(1/1000:ℝ) = Nₛ^(1+1/1000:ℝ) := by
    rw [Real.rpow_add hn,Real.rpow_one]
  rw [he,← Real.rpow_mul hn.le]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [S.real_large]) (by norm_num)

lemma signed_factor {ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ ≤ 2) :
    2 * (|S.increment ℓ| * (6023*Real.sqrt (Nₛ * Real.log S.N)) +
      (S.n ℓ:ℝ)*(3/(S.n ℓ:ℝ))) ≤ zₛ ℓ := by
  have ht : S.increment ℓ ≤ Nₛ^(exponent ℓ) := by
    interval_cases ℓ
    · exact h.schedule.first.2
    exact h.schedule.second.2
  have ha : 1/1000 + (exponent ℓ + 501/1000) ≤ densityQExponent ℓ := by
    interval_cases ℓ <;> norm_num [densityQExponent,exponent]
  have hb : 1/1000 ≤ densityQExponent ℓ := by interval_cases ℓ <;> norm_num [densityQExponent]
  have he := (h.large.absorb (C:=64*6023) le_rfl (by norm_num) ha).trans (S.densityQ_lower hℓ)
  have hc := (h.large.absorb_constant (C:=192) le_rfl (by norm_num) hb).trans (S.densityQ_lower hℓ)
  have hf := mul_le_mul ht h.sine_power (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [Real.rpow_add S.real_pos] at he
  rw [abs_of_nonneg (h.increment_nonneg _),mul_div_cancel₀ _
    (Nat.cast_pos.mpr (S.n_pos ℓ) : (0:ℝ)<S.n ℓ).ne']
  linarith [h.scale_lower hℓ]

theorem factors {s : S.Signs} (hs : S.Balanced s) {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    Blocks.Factors ((S.tree s).site ℓ) (S.rateChange s J δ ℓ) (zₛ ℓ) (S.earlyRadius ℓ) := by
  refine ⟨S.change_paired _ _ _ _,h.early_size s hℓ,h.radius_le hℓ,?_⟩
  rw [ZMod.card]
  by_cases h0 : ℓ = 0
  · subst ℓ
    refine ⟨_,0,S.earlyRadius 0,trivial_sine _,fun i => ?_,?_⟩
    · simpa using h.early_size s (by decide : 0 ≤ 2) (i,true)
    simp only [abs_zero,zero_mul,zero_add]; exact h.initial_factor
  exact ⟨_,S.increment ℓ,3/(S.n ℓ:ℝ),hs ℓ hℓ,
    h.phase_error s (Nat.pos_of_ne_zero h0) hℓ,h.signed_factor (Nat.pos_of_ne_zero h0) hℓ⟩

#print axioms factors
#print axioms earlyError_bound
#print axioms lower_multiplier
end DensityInputs
end SectionFive.Scale
