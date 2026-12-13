import EightTaylor

/-!
# Site and alias errors for the integer harmonics

Both estimates leave one copy of 1+K/n for the circle grid estimate.
The shifted estimate only requires the admissibility already present
in the construction of the measure. The Taylor estimate also uses
the sharper displacement bound of the integer iteration.
-/

namespace SectionEight

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open SectionNine
open SectionFive (Scale)
open SectionFive.Scale (dominantFactor dominantFactor_positive)
open SectionSeven (T P envelope sampling affine phaseRatio phaseRatio_norm exponential X)
open SectionSeven.SiteFactor (rounding rounding_bound anchor_identity)
open SectionNine.ComplexBand (rate domain trace loss rate_disk rate_diff loss_pos)
open Metric

variable (S : Scale) {s : S.Signs} {J D : ℝ} {δ : S.Shift}

def TaylorFactor (D : ℝ) := 16 * dominantFactor * loss * (rawFactor D + 2)

theorem TaylorFactor_pos (D : ℝ) : 0 < TaylorFactor D := by
  have := dominantFactor_positive
  have := rawFactor_pos D
  have := loss_pos
  unfold TaylorFactor
  positivity

theorem model_identity (h : S.DensityInputs J δ) (hs : S.Balanced s) (i : Node S.n) :
    T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i
      ((S.tree s).grid.anchor i) - model S δ i =
      (fun ξ => phaseRatio S.v i.1 i.2.2 *
        (P S.W S.v i.1 i.2.2 * errorProfile S s δ i) ξ) := by
  rw [anchor_identity S h hs]
  funext ξ
  simp only [model,Pi.sub_apply,Pi.mul_apply,errorProfile,signedDelta,exponential,defect]
  ring

theorem taylor_cost (D : ℝ) (k ℓ : ℕ) :
    16*(dominantFactor*(S.N:ℝ)^5*S.E k ℓ)*
      (loss*(rawFactor D/(S.N:ℝ)^38*(1+X S.n k ℓ)^2*Real.exp (X S.n k ℓ))) ≤
    TaylorFactor D/(S.N:ℝ)^30 * S.E k ℓ * (1+X S.n k ℓ)^5 * Real.exp (X S.n k ℓ) := by
  have hn := S.real_pos
  have h1 : 1 ≤ (S.N:ℝ) := by linarith [S.real_large]
  have hd := dominantFactor_positive
  have he := S.E_pos k ℓ
  have hg := rawFactor_pos D
  have hc := loss_pos
  have hx := S.X_pos k ℓ
  have hL : 16 * dominantFactor * loss * rawFactor D ≤ TaylorFactor D :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (by positivity)
  calc
    _ = (16*dominantFactor*loss*rawFactor D)/(S.N:ℝ)^33 * S.E k ℓ *
        (1+X S.n k ℓ)^2*Real.exp (X S.n k ℓ) := by field_simp
    _ ≤ _ := by
      have := TaylorFactor_pos D
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right
          (div_le_div₀ this.le hL (by positivity)
            (pow_le_pow_right₀ h1 (by decide))) he.le)
        (pow_le_pow_right₀ (le_add_of_nonneg_right hx.le) (by decide))
        (by positivity) (by positivity)) (Real.exp_pos _).le

/-- Difference of the exact normalized site weight and the affine model. -/
theorem taylor_symbol (h : S.DensityInputs J δ) (hs : S.Balanced s)
    (hD : 0 ≤ D) (hδ : Small S D δ) (k : ℕ) (i : Node S.n) :
    Symbol k (TaylorFactor D/(S.N:ℝ)^30 * S.E k i.1 *
      (1+X S.n k i.1)^5 * Real.exp (X S.n k i.1))
      (T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i
        ((S.tree s).grid.anchor i) - model S δ i) := by
  rw [model_identity S h hs]
  have hp := (S.dominant h.schedule).principal k i.1 i.2.2
  have ht := defect_symbol S h hD hδ s k i
  apply ((hp.mul ht).const_mul _).mono
  rw [phaseRatio_norm,one_mul]
  exact taylor_cost S D _ _

theorem shifted_cost (D : ℝ) (k ℓ : ℕ) :
    16*(dominantFactor/(S.N:ℝ)^100*S.E k ℓ)*
      (loss*(2*(1+X S.n k ℓ))) ≤
    TaylorFactor D/(S.N:ℝ)^100 * S.E k ℓ * (1+X S.n k ℓ)^5 * Real.exp (X S.n k ℓ) := by
  have hn := S.real_pos
  have hd := dominantFactor_positive
  have he := S.E_pos k ℓ
  have hg := rawFactor_pos D
  have hc := loss_pos
  have hx := S.X_pos k ℓ
  have hL : 16 * dominantFactor * loss * 2 ≤ TaylorFactor D :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hg.le) (by positivity)
  calc
    _ = (16*dominantFactor*loss*2)/(S.N:ℝ)^100 * S.E k ℓ *
        (1+X S.n k ℓ)*1 := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hL (by positivity)) he.le)
        (le_self_pow₀ (le_add_of_nonneg_right hx.le) (by decide))
        (by positivity) (by have := TaylorFactor_pos D;positivity))
      (Real.one_le_exp hx.le) zero_le_one (by have := TaylorFactor_pos D;positivity)

/-- All nonzero aliases are supported where the level weight is tiny.
D may be chosen to match the Taylor bound for the same grid. -/
theorem shifted_symbol (h : S.DensityInputs J δ) (D : ℝ) (k : ℕ) (i : Node S.n) :
    Symbol k (TaylorFactor D/(S.N:ℝ)^100 * S.E k i.1 *
      (1+X S.n k i.1)^5 * Real.exp (X S.n k i.1))
      (model S δ i * shiftCut S.n i.1) := by
  have he : model S δ i * shiftCut S.n i.1 = (fun ξ =>
      phaseRatio S.v i.1 i.2.2 * ((P S.W S.v i.1 i.2.2 * shiftCut S.n i.1) *
        (fun ξ => 1 + affine ξ * signedDelta S δ i)) ξ) := by
    funext ξ
    simp only [Pi.mul_apply,model,signedDelta]
    ring
  rw [he]
  have hp := (S.dominant h.schedule).shifted k i.1 i.2.2
  have ht := linear_symbol S h k i
  apply ((hp.mul ht).const_mul _).mono
  rw [phaseRatio_norm,one_mul]
  exact shifted_cost S D _ _

#print axioms taylor_symbol
#print axioms shifted_symbol
end
end SectionEight
