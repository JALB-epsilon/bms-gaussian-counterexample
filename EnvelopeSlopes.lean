import EnvelopeAbsorption

/-!
# Removing the common exponential before differentiation

Fix the sign at the point of evaluation and subtract the limiting
logarithmic slope of that sign. On a dyadic band the remaining slope
costs at most 128 N^(11/10) (1+X), up to the exponential loss of the
opposite sign. That loss absorbs four powers of the extra slope.
-/

open Set Filter Real
open SectionSeven
open SectionNine (dyad Window Profile Symbol ScaledAt)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


def center (ξ : ℝ) := 2 * π * SectionNine.sign (orientation ξ) * S.vInf

def penalty (ℓ : ℕ) (τ : Bool) (ξ : ℝ) :=
  if τ = orientation ξ then 0 else 4 * π * S.v ℓ * |ξ|

def growth : ℝ := 128 * (S.N:ℝ)^(11/10:ℝ)

def slopeFactor := 24 * Real.exp 1

lemma slopeFactor_one : 1 ≤ slopeFactor := by
  unfold slopeFactor
  linarith [Real.add_one_le_exp 1]

lemma slopeFactor_pos : 0 < slopeFactor := zero_lt_one.trans_le slopeFactor_one

lemma growth_large : 128 ≤ S.growth := by
  unfold growth
  linarith [S.rpow_ge_one (by norm_num : (0:ℝ) ≤ 11/10)]

lemma growth_one : 1 ≤ S.growth := by linarith [S.growth_large]
lemma growth_pos : 0 < S.growth := zero_lt_one.trans_le S.growth_one

lemma growth_power : S.growth ^ 4 ≤ 128^4 * (S.N:ℝ)^5 := by
  rw [growth,mul_pow,← Real.rpow_mul_natCast S.real_pos.le,← Real.rpow_natCast S.N 5]
  exact mul_le_mul_of_nonneg_left (S.rpow_mono (by norm_num)) (by norm_num)

lemma penalty_nonneg (ℓ : ℕ) (τ : Bool) (ξ : ℝ) : 0 ≤ S.penalty ℓ τ ξ := by
  have := S.v_pos ℓ
  unfold penalty
  split_ifs <;> positivity

lemma fraction_penalty (ℓ : ℕ) (τ : Bool) (ξ : ℝ) :
    S.fraction ℓ τ ξ = S.peak ℓ ξ * Real.exp (-(S.penalty ℓ τ ξ)) := by
  unfold penalty
  split_ifs with ht
  · rw [ht,S.fraction_oriented,neg_zero,Real.exp_zero,mul_one]
  · have he : τ = !(orientation ξ) := by
      cases h : orientation ξ <;> cases τ <;> simp_all
    rw [he,S.fraction_opposite]

lemma centered_slope (ℓ : ℕ) (ξ : ℝ) :
    |S.slope (S.center ξ) ℓ (orientation ξ)| = 2*π * (S.vInf-S.v ℓ) := by
  have hv := S.v_le_limit ℓ
  rw [slope,center]
  cases orientation ξ <;> simp only [SectionNine.sign,ite_true,Bool.false_eq_true,if_false,
    mul_one,mul_neg,neg_mul]
  · rw [abs_of_nonneg]
    · ring
    · linarith [mul_le_mul_of_nonneg_left hv Real.pi_pos.le]
  · rw [abs_of_nonpos]
    · ring
    · linarith [mul_le_mul_of_nonneg_left hv Real.pi_pos.le]

lemma opposite_slope (ℓ : ℕ) (ξ : ℝ) :
    |S.slope (S.center ξ) ℓ (!(orientation ξ))| ≤
      |S.slope (S.center ξ) ℓ (orientation ξ)| + 4*π*S.v ℓ := by
  have he : SectionNine.sign (!(orientation ξ)) = -SectionNine.sign (orientation ξ) := by
    cases orientation ξ <;> simp [SectionNine.sign]
  have hs : |SectionNine.sign (orientation ξ)| = 1 := by
    cases orientation ξ <;> simp [SectionNine.sign]
  have hw : 0 < 4*π*S.v ℓ := by have := S.v_pos ℓ; positivity
  have ht := abs_sub_le (2*π*SectionNine.sign (!(orientation ξ))*S.v ℓ)
    (2*π*SectionNine.sign (orientation ξ)*S.v ℓ) (S.center ξ)
  rw [he,show 2*π*(-SectionNine.sign (orientation ξ))*S.v ℓ -
    2*π*SectionNine.sign (orientation ξ)*S.v ℓ =
    -(4*π*S.v ℓ)*SectionNine.sign (orientation ξ) by ring,
    abs_mul,abs_neg,abs_of_pos hw,hs,mul_one,add_comm] at ht
  rw [slope,slope,he]
  exact ht

lemma scaled_centered (hS : S.Ready) (k ℓ : ℕ) (ξ : ℝ) :
    dyad k * |S.slope (S.center ξ) ℓ (orientation ξ)| ≤ S.growth * X S.n k ℓ := by
  rw [S.centered_slope]
  apply (mul_le_mul_of_nonneg_left (S.scaled_v_tail hS ℓ) (SectionNine.dyad_pos k).le).trans_eq
  rw [growth,X]
  ring

private lemma scaled_extra (hS : S.Ready) {k : ℕ} (ℓ : ℕ) {ξ : ℝ} (hξ : ξ ∈ Window k) :
    dyad k * (4*π*S.v ℓ) ≤ S.growth * (1+4*π*S.v ℓ*|ξ|) := by
  have hv := S.v_pos ℓ
  have hg := S.growth_large
  rcases hξ.2 with rfl|hh
  · rw [dyad,pow_zero,one_mul]
    have h1 := (hS.v_le ℓ).trans (S.rpow_mono (v := 11/10) (by norm_num))
    have h2 : 4*π*S.v ℓ ≤ S.growth := by
      rw [growth]
      linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hv.le]
    exact h2.trans (le_mul_of_one_le_right S.growth_pos.le (by
      have h : 0 ≤ 4*π*S.v ℓ*|ξ| := by positivity
      linarith))
  · have hh' : dyad k ≤ 2*|ξ| := by linarith
    have hp : 0 ≤ 4*π*S.v ℓ := by positivity
    have ht := mul_le_mul_of_nonneg_right (show 2 ≤ S.growth by linarith)
      (mul_nonneg hp (abs_nonneg ξ))
    linarith [mul_le_mul_of_nonneg_right hh' hp]

lemma slope_cost (hS : S.Ready) {k : ℕ} (ℓ : ℕ) (τ : Bool) {ξ : ℝ} (hξ : ξ ∈ Window k) :
    dyad k * |S.slope (S.center ξ) ℓ τ| ≤
      S.growth * (1+X S.n k ℓ) * (1+S.penalty ℓ τ ξ) := by
  have hg := S.growth_pos
  have hx := S.X_pos k ℓ
  have hb := S.scaled_centered hS k ℓ ξ
  unfold penalty
  split_ifs with ht
  · rw [ht]
    linarith
  · have he : τ = !(orientation ξ) := by
      cases h : orientation ξ <;> cases τ <;> simp_all
    rw [he]
    have hv := S.v_pos ℓ
    have hc : 0 ≤ S.growth * X S.n k ℓ * (4*π*S.v ℓ*|ξ|) := by positivity
    linarith [S.scaled_extra hS ℓ hξ,
      mul_le_mul_of_nonneg_left (S.opposite_slope ℓ ξ) (SectionNine.dyad_pos k).le]

lemma absorb_penalty {i : ℕ} (hi : i ≤ 4) {u : ℝ} (hu : 0 ≤ u) :
    (1+u)^i * Real.exp (-u) ≤ slopeFactor := by
  have he := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos 4) : (0:ℝ) < ↑(4:ℕ).factorial)).mp
    (Real.pow_div_factorial_le_exp (1+u) (by positivity) 4)
  rw [Real.exp_add] at he
  have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ 1+u by linarith) hi
  rw [slopeFactor,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  norm_num [Nat.factorial] at he
  linarith

lemma tilted_cost (hS : S.Ready) {k i : ℕ} (ℓ : ℕ) (τ : Bool) {ξ : ℝ}
    (hξ : ξ ∈ Window k) (hi : i ≤ 4) :
    dyad k ^ i * |S.slope (S.center ξ) ℓ τ ^ i * S.tilted (S.center ξ) ℓ τ ξ| ≤
      slopeFactor * S.growth ^ i * ((1+X S.n k ℓ)^4 * S.peak ℓ ξ) *
        S.series (S.center ξ) 0 ξ := by
  have hd := SectionNine.dyad_pos k
  have hx := S.X_pos k ℓ
  have hg := S.growth_pos
  have hu := S.penalty_nonneg ℓ τ ξ
  have hp := S.peak_pos ℓ ξ
  have hb := S.series_pos (S.center ξ) ξ
  rw [abs_mul,abs_pow,abs_of_pos (S.tilted_pos _ _ _ _),←mul_assoc,←mul_pow]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (S.slope_cost hS ℓ τ hξ) i)
    (S.tilted_pos _ _ _ _).le).trans
  rw [←S.fraction_tilted,S.fraction_penalty,mul_pow,mul_pow]
  have ha := mul_le_mul (absorb_penalty hi hu)
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+X S.n k ℓ) hi)
    (by positivity) slopeFactor_pos.le
  linarith [mul_le_mul_of_nonneg_right ha
    (show 0 ≤ S.growth ^ i * S.peak ℓ ξ * S.series (S.center ξ) 0 ξ by positivity)]

end SectionFive.Scale
