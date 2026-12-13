import CircleModel
import OffAnchorCost
import IntegerRegroup

/-!
# Single-level scale for the integer harmonics

The grid average costs a factor 1 + K/n. Five powers are already in the
symbol estimates. Together these give the sixth power in the summable
weight of Section 7. The cutoff loss in the diagonal is smaller.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SectionEight
open IntegerBands SignedGrid SectionSeven SectionNine
open SectionFive (Scale)
open SectionFive.Scale (dominantFactor dominantFactor_positive offFactor offFactor_pos)

variable (S : Scale) {u : Seq} {J : ℝ} {δ : S.Shift} {s : S.Signs}

def gridWeight (k ℓ : ℕ) (D : ℝ) : ℝ :=
  D/(S.N:ℝ)^30 * S.E k ℓ * (1 + X S.n k ℓ)^5 * Real.exp (X S.n k ℓ)

lemma x_nonneg (k ℓ : ℕ) : 0 ≤ X S.n k ℓ :=
  div_nonneg (dyad_pos k).le (Nat.cast_nonneg _)

lemma gridWeight_nonneg (k ℓ : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ gridWeight S k ℓ D := by
  have := S.E_pos k ℓ
  have := x_nonneg S k ℓ
  unfold gridWeight
  positivity

lemma gridWeight_sum (k ℓ : ℕ) (D F : ℝ) :
    gridWeight S k ℓ D + gridWeight S k ℓ F = gridWeight S k ℓ (D+F) := by
  unfold gridWeight
  ring

lemma gridWeight_cost (k ℓ : ℕ) (D : ℝ) :
    2048*bandConstant*gridWeight S k ℓ D * (1+dyad k/S.n ℓ) =
    (2048*bandConstant*D)/(S.N:ℝ)^30 * levelWeight S.n S.E k ℓ := by
  unfold gridWeight levelWeight X
  ring

lemma weight_small (k ℓ : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    D/(S.N:ℝ)^100 * S.E k ℓ ≤ gridWeight S k ℓ D := by
  have hn := S.real_pos
  have he := S.E_pos k ℓ
  have hx := x_nonneg S k ℓ
  have h1 : (S.N:ℝ)^30 ≤ (S.N:ℝ)^100 := pow_le_pow_right₀ S.N_one (by decide)
  have h2 : 1 ≤ (1+X S.n k ℓ)^5 := one_le_pow₀ (by linarith)
  have h3 := Real.one_le_exp hx
  unfold gridWeight
  calc
    _ ≤ D/(S.N:ℝ)^30 * S.E k ℓ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hD (by positivity) h1) he.le
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) h2).trans
      (le_mul_of_one_le_right (by positivity) h3)

lemma alias_bound (h : S.DensityInputs J δ) (k ℓ : ℕ) (τ : Bool) (y : ℝ) :
    ‖test partition k (aliases S δ ℓ τ) y‖ ≤
      (2048*bandConstant*TaylorFactor deltaConstant)/(S.N:ℝ)^30 *
        levelWeight S.n S.E k ℓ := by
  have ht := TaylorFactor_pos deltaConstant
  rw [←gridWeight_cost]
  apply grid_symbol partition_bands (gridWeight_nonneg S k ℓ ht.le)
  intro r
  have hf := shifted_symbol S h deltaConstant k ⟨ℓ,r,τ⟩
  apply hf.mono
  have hn := S.real_pos
  have he := S.E_pos k ℓ
  have hx := x_nonneg S k ℓ
  change TaylorFactor deltaConstant/(S.N:ℝ)^100 * S.E k ℓ * (1 + X S.n k ℓ)^5 *
    Real.exp (X S.n k ℓ) ≤ _
  unfold gridWeight
  gcongr
  exact S.N_one
  decide

def uncut (u : Seq) (ℓ : ℕ) (τ : Bool) (i : ℤ) := P S.W S.v ℓ τ i * u i

lemma diagonal_error (u : Seq) (ℓ : ℕ) (τ : Bool) :
    diagonal S u ℓ τ - uncut S u ℓ τ =
      -(samples (P S.W S.v ℓ τ * (1 - cutoff (levelCut S.n) ℓ)) * u) := by
  funext i
  simp only [Pi.sub_apply,diagonal,uncut,Pi.neg_apply,Pi.mul_apply,
    samples,Pi.one_apply,theta,cutoff]
  ring

lemma diagonal_bound (h : S.DensityInputs J δ)
    (hu : u ∈ admissible partition (1/(S.N:ℝ)^20)) (k ℓ : ℕ) (τ : Bool) (y : ℝ) :
    ‖test partition k (diagonal S u ℓ τ - uncut S u ℓ τ) y‖ ≤
      (circleConstant bandConstant * dominantFactor)/(S.N:ℝ)^30 *
        levelWeight S.n S.E k ℓ := by
  rw [diagonal_error,test_neg,norm_neg]
  have hn := S.real_pos
  have hc : 0 ≤ circleConstant bandConstant := by
    have := bandConstant_pos
    unfold circleConstant
    positivity
  have he := S.E_pos k ℓ
  have hd := dominantFactor_positive
  have hr : 1/(S.N:ℝ)^20 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ S.N_one)
  have hx := x_nonneg S k ℓ
  have hm := multiply_band partition_bands ((S.dominant h.schedule).diagonal k ℓ τ)
    (by positivity) hu.2 y
  apply hm.trans
  calc
    _ ≤ circleConstant bandConstant * (dominantFactor/(S.N:ℝ)^100 * S.E k ℓ) :=
      mul_le_of_le_one_right (by positivity) hr
    _ ≤ circleConstant bandConstant * gridWeight S k ℓ dominantFactor :=
      mul_le_mul_of_nonneg_left (weight_small S k ℓ hd.le) hc
    _ ≤ circleConstant bandConstant * gridWeight S k ℓ dominantFactor * (1+X S.n k ℓ) :=
      le_mul_of_one_le_right (mul_nonneg hc (gridWeight_nonneg S k ℓ hd.le)) (by linarith)
    _ = _ := by unfold gridWeight levelWeight; ring

#print axioms alias_bound
#print axioms diagonal_bound
end SectionEight
