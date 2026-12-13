import EnvelopeBasic

/-!
# A telescoping bound for all dyadic bands

Write X = K/nℓ. For ℓ ≥ 1 the difference between 1/(1+X) and
1/(1+2X) is comparable to min(X,1/X). It telescopes as the grid
doubles. Assigning mass one to the first level gives a uniform budget
of two. We divide these masses by the weight in the sampling estimate.
-/

open Set Filter Real
open SectionSeven
open SectionNine (dyad Window Profile Symbol ScaledAt)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


lemma X_pos (k ℓ : ℕ) : 0 < X S.n k ℓ :=
  div_pos (SectionNine.dyad_pos _) (Nat.cast_pos.mpr (S.n_pos _))

lemma X_mul_n (k ℓ : ℕ) : X S.n k ℓ * (S.n ℓ:ℝ) = dyad k :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr (S.n_pos ℓ)).ne'

lemma X_step (k ℓ : ℕ) : X S.n k ℓ = 2 * X S.n k (ℓ+1) := by
  have hn : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos _)
  rw [X,X,S.n_succ,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

def allowance (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | ℓ+1 => 1 / (1+X S.n k (ℓ+1)) - 1 / (1+X S.n k ℓ)

def E (k ℓ : ℕ) :=
  S.allowance k ℓ / ((1+X S.n k ℓ)^6 * Real.exp (X S.n k ℓ))

lemma allowance_eq (k ℓ : ℕ) : S.allowance k (ℓ+1) =
    X S.n k (ℓ+1) / ((1+X S.n k (ℓ+1))*(1+2*X S.n k (ℓ+1))) := by
  have hx := S.X_pos k (ℓ+1)
  rw [allowance,S.X_step k ℓ]
  field_simp
  ring

lemma allowance_pos (k ℓ : ℕ) : 0 < S.allowance k ℓ := by
  cases ℓ with
  | zero => norm_num [allowance]
  | succ i =>
    have := S.X_pos k (i+1)
    rw [S.allowance_eq]
    positivity

lemma E_pos (k ℓ : ℕ) : 0 < S.E k ℓ :=
  div_pos (S.allowance_pos k ℓ) (by have := S.X_pos k ℓ; positivity)

lemma weight_eq (k ℓ : ℕ) : levelWeight S.n S.E k ℓ = S.allowance k ℓ := by
  have := S.X_pos k ℓ
  rw [levelWeight,E,mul_div_cancel₀ _ (by positivity)]

lemma E_weighted (k ℓ : ℕ) :
    (1+X S.n k ℓ)^6 * Real.exp (X S.n k ℓ) * S.E k ℓ = S.allowance k ℓ :=
  S.weight_eq _ _

lemma allowance_small (k ℓ : ℕ) (hx : X S.n k ℓ ≤ 1) :
    X S.n k ℓ ≤ 6 * S.allowance k ℓ := by
  have hp := S.X_pos k ℓ
  cases ℓ with
  | zero => rw [allowance]; linarith
  | succ ℓ =>
    rw [S.allowance_eq,←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (6:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    nlinarith

lemma allowance_large (k ℓ : ℕ) (hx : 1 ≤ X S.n k ℓ) :
    1 ≤ 6 * X S.n k ℓ * S.allowance k ℓ := by
  have hp := S.X_pos k ℓ
  cases ℓ with
  | zero => rw [allowance]; linarith
  | succ ℓ =>
    rw [S.allowance_eq,←mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith

lemma allowance_partial (k m : ℕ) : ∑ ℓ ∈ Finset.range m, S.allowance k ℓ ≤ 2 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ',allowance]
    have ht : ∑ i ∈ Finset.range m, S.allowance k (i+1) =
        1 / (1+X S.n k m) - 1 / (1+X S.n k 0) :=
      Finset.sum_range_sub (fun i => 1 / (1+X S.n k i)) _
    rw [ht]
    have hp := S.X_pos k m
    have hb : 1 / (1+X S.n k m) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h0 : 0 < 1 / (1+X S.n k 0) := by have := S.X_pos k 0; positivity
    linarith

lemma allowance_summable (k : ℕ) : Summable (S.allowance k) :=
  summable_of_sum_range_le (fun ℓ => (S.allowance_pos k ℓ).le) (S.allowance_partial k)

lemma allowance_sum (k : ℕ) : (∑' ℓ, S.allowance k ℓ) ≤ 2 :=
  Real.tsum_le_of_sum_range_le (fun ℓ => (S.allowance_pos k ℓ).le) (S.allowance_partial k)

lemma level_summable (k : ℕ) : Summable (levelWeight S.n S.E k) := by
  rw [show levelWeight S.n S.E k = S.allowance k by funext ℓ; exact S.weight_eq k ℓ]
  exact S.allowance_summable k

/-- Uniform weighted budget for the normalized symbols. -/
theorem level_budget (k : ℕ) : (∑' ℓ, levelWeight S.n S.E k ℓ) ≤ 2 := by
  simp only [S.weight_eq]
  exact S.allowance_sum _

lemma E_le (k ℓ : ℕ) : S.E k ℓ ≤ S.allowance k ℓ := by
  rw [E]
  have hx := S.X_pos k ℓ
  have ht : 1 ≤ (1+X S.n k ℓ)^6 * Real.exp (X S.n k ℓ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_exp_iff.mpr hx.le)
  exact div_le_self (S.allowance_pos _ _).le ht

lemma E_summable (k : ℕ) : Summable (S.E k) :=
  Summable.of_nonneg_of_le (fun ℓ => (S.E_pos k ℓ).le) (S.E_le k) (S.allowance_summable k)

lemma E_budget (k : ℕ) : (∑' ℓ, S.E k ℓ) ≤ 2 :=
  ((S.E_summable k).tsum_le_tsum (S.E_le k) (S.allowance_summable k)).trans (S.allowance_sum k)

end SectionFive.Scale
