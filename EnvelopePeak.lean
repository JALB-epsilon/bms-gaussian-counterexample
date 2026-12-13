import EnvelopeBudget

/-!
# Separation of neighboring levels

Above a crossing the branch to its left loses exponentially. Below a
crossing the next branch loses by a fixed inverse power of N. These
two estimates prove the cutoff error bound and the two tails of the
dyadic envelope. No supremum over a band is needed.
-/

open Set Filter Real
open SectionSeven
open SectionNine (dyad Window Profile Symbol ScaledAt)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


lemma peak_after (ℓ : ℕ) (ξ : ℝ) : S.peak ℓ ξ ≤
    Real.exp (-(S.loss ℓ * (|ξ| / S.k ℓ - 1))) := by
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),← S.peak_succ]
  exact S.peak_le_one _ _

lemma exp_neg_log (m : ℕ) :
    Real.exp (-((m:ℝ)*Real.log S.N)) = 1 / (S.N:ℝ)^m := by
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log S.real_pos,one_div]

lemma loss_quarter (ℓ : ℕ) :
    Real.exp (-(S.loss ℓ/4)) ≤ 1 / (S.N:ℝ)^1900 := by
  rw [← S.exp_neg_log,Real.exp_le_exp,Nat.cast_ofNat]
  linarith [S.loss_lower ℓ,S.log_pos]

lemma peak_before {ℓ : ℕ} {ξ : ℝ} (h : |ξ| ≤ 3 * S.k ℓ / 4) :
    S.peak (ℓ+1) ξ ≤ S.peak ℓ ξ * (1 / (S.N:ℝ)^1900) := by
  rw [S.peak_succ]
  apply mul_le_mul_of_nonneg_left _ (S.peak_pos _ _).le
  apply le_trans _ (S.loss_quarter ℓ)
  rw [Real.exp_le_exp]
  have ht : |ξ| / S.k ℓ ≤ 3/4 :=
    (div_le_iff₀ (S.k_pos _)).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left ht (S.loss_pos ℓ).le]

lemma peak_low {ℓ : ℕ} {ξ : ℝ} (hne : ℓ ≠ 0) (h : |ξ| ≤ 3*(S.n ℓ:ℝ)/512) :
    S.peak ℓ ξ ≤ 1 / (S.N:ℝ)^1900 := by
  obtain _|ℓ := ℓ
  · contradiction
  rw [S.n_succ,Nat.cast_mul,Nat.cast_ofNat] at h
  have hb : |ξ| ≤ 3 * S.k ℓ / 4 := by rw [k]; linarith
  exact (S.peak_before hb).trans
    (mul_le_of_le_one_left (by positivity) (S.peak_le_one _ _))

lemma peak_high {ℓ : ℕ} {ξ : ℝ} (h : 3*(S.n ℓ:ℝ)/128 ≤ |ξ|) :
    S.peak ℓ ξ ≤ 1 / (S.N:ℝ)^1900 := by
  refine (S.peak_after ℓ ξ).trans (le_trans ?_ (S.loss_quarter ℓ))
  rw [Real.exp_le_exp]
  have ht : 3/2 ≤ |ξ| / S.k ℓ :=
    (le_div_iff₀ (S.k_pos _)).mpr (by rw [k]; linarith)
  linarith [mul_le_mul_of_nonneg_left ht (S.loss_pos ℓ).le,S.loss_pos ℓ]

lemma peak_small_step {k ℓ : ℕ} {ξ : ℝ} (hξ : ξ ∈ Window k)
    (hx : X S.n k (ℓ+1) ≤ 1/512) :
    S.peak (ℓ+1) ξ ≤ S.peak ℓ ξ / (S.N:ℝ)^2 := by
  have h : dyad k ≤ (S.n (ℓ+1):ℝ)/512 := by
    rw [X,div_le_iff₀ (Nat.cast_pos.mpr (S.n_pos _))] at hx
    linarith
  rw [S.n_succ,Nat.cast_mul,Nat.cast_ofNat] at h
  have hb : |ξ| ≤ 3 * S.k ℓ / 4 := by
    rw [SectionFive.Scale.k]
    linarith [hξ.1,S.n_one ℓ]
  refine (S.peak_before hb).trans ?_
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (S.peak_pos _ _).le (pow_pos S.real_pos _)
    (pow_le_pow_right₀ S.N_one (by decide))

lemma peak_square {k : ℕ} {ξ : ℝ} (hξ : ξ ∈ Window k) (ℓ : ℕ) :
    S.peak (ℓ+1) ξ ≤ (512 * X S.n k (ℓ+1))^2 := by
  induction ℓ with
  | zero =>
    by_cases hx : X S.n k 1 ≤ 1/512
    · refine (S.peak_small_step (ℓ := 0) hξ hx).trans ?_
      have hn : (S.n 1:ℝ) = 2*S.N := by rw [S.n_real,pow_one]
      apply le_trans (div_le_div_of_nonneg_right (S.peak_le_one _ _) (sq_nonneg _))
      rw [← one_pow (M := ℝ) 2,← div_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [X,hn]
      have ht := S.real_pos
      field_simp
      linarith [SectionNine.dyad_one k]
    · exact (S.peak_le_one _ _).trans (one_le_pow₀ (by linarith))
  | succ ℓ ih =>
    by_cases hx : X S.n k (ℓ+1+1) ≤ 1/512
    · refine (S.peak_small_step hξ hx).trans ?_
      rw [S.X_step k (ℓ+1)] at ih
      rw [div_le_iff₀ (pow_pos S.real_pos _)]
      have hh : (2:ℝ)^2 ≤ (S.N:ℝ)^2 := pow_le_pow_left₀
        (by norm_num) (by linarith [S.real_large]) _
      linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (512 * X S.n k (ℓ+1+1)))]
    · exact (S.peak_le_one _ _).trans (one_le_pow₀ (by linarith))

lemma peak_small {k ℓ : ℕ} {ξ : ℝ} (hξ : ξ ∈ Window k) (hx : X S.n k ℓ ≤ 1) :
    Real.sqrt (S.peak ℓ ξ) ≤ 3072 * S.allowance k ℓ := by
  cases ℓ with
  | zero =>
    rw [allowance]
    exact (Real.sqrt_le_one.mpr (S.peak_le_one _ _)).trans (by norm_num)
  | succ ℓ =>
    have h := Real.sqrt_le_sqrt (S.peak_square hξ ℓ)
    rw [Real.sqrt_sq (by have := S.X_pos k (ℓ+1); positivity)] at h
    linarith [S.allowance_small k (ℓ+1) hx]

lemma window_lower {k ℓ : ℕ} {ξ : ℝ} (hξ : ξ ∈ Window k) (hx : 1 ≤ X S.n k ℓ) :
    dyad k / 2 ≤ |ξ| := by
  rcases hξ.2 with rfl|h
  · have ht := (one_le_div (Nat.cast_pos.mpr (S.n_pos ℓ))).mp hx
    rw [dyad,pow_zero] at ht
    have hm : (S.N:ℝ) ≤ ↑(S.n ℓ) := by exact_mod_cast S.n_large ℓ
    linarith [S.real_large]
  exact h

lemma peak_large {k ℓ : ℕ} {ξ : ℝ} (hξ : ξ ∈ Window k) (hx : 1 ≤ X S.n k ℓ) :
    Real.sqrt (S.peak ℓ ξ) ≤ Real.exp (-(S.loss ℓ * X S.n k ℓ)) := by
  have ht : 32*X S.n k ℓ ≤ |ξ|/S.k ℓ := by
    rw [le_div_iff₀ (S.k_pos _),SectionFive.Scale.k]
    linarith [S.window_lower hξ hx,S.X_mul_n k ℓ]
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,(S.peak_after ℓ ξ).trans ?_⟩
  rw [sq,← Real.exp_add,Real.exp_le_exp]
  have hb : 2 * X S.n k ℓ ≤ |ξ|/S.k ℓ - 1 := by linarith
  linarith [mul_le_mul_of_nonneg_left hb (S.loss_pos ℓ).le]

end SectionFive.Scale
