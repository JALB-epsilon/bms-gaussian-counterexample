import NineCauchy
import AnchorIdentity
import EnvelopeDominant

/-!
# Integer-band displacement multipliers

The affine frequency used by both equations is bounded away from zero
on each complex disk of radius K/64. Its reciprocal therefore gains
a factor K⁻¹ including four scaled derivatives. The site model retains
the signed phase and the first Taylor term.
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

def divConstant := 16*bandConstant*loss*2

theorem divConstant_pos : 0 < divConstant := by
  have := loss_pos
  have := bandConstant_pos
  unfold divConstant
  positivity

theorem rate_affine (ξ : ℝ) : rate ξ = affine ξ :=
  (ComplexBand.rate_real zero_lt_one _).trans (SectionSeven.affine_eq zero_lt_one _)

theorem inv_affine_symbol (k : ℕ) :
    Symbol k (loss*(2/dyad k)) (fun ξ => (affine ξ)⁻¹) := by
  let f (w : ℂ) := (rate w)⁻¹
  have hf : DifferentiableOn ℂ f domain :=
    rate_diff.differentiableOn.inv (fun _ hw => hw)
  have he : (fun ξ => (affine ξ)⁻¹) = trace f := by
    funext ξ
    rw [trace,←rate_affine]
  have hk := dyad_pos k
  rw [he]
  apply ComplexBand.symbol hf (by positivity)
  intro x hx w hw
  unfold f
  rw [norm_inv,←one_div]
  exact (one_div_le_one_div_of_le (by positivity) (rate_disk hx hw).1).trans
    (le_of_eq (by field_simp))

/-- Uniform gain for the grid displacement in the integer equation. -/
theorem divCut_symbol (k ℓ : ℕ) :
    Symbol k (divConstant / dyad k) (fun ξ => cutoff (levelCut S.n) ℓ ξ / affine ξ) := by
  have hh := (levelCut_symbol S.n S.n_pos ℓ k).mul (inv_affine_symbol k)
  have he : (fun ξ => cutoff (levelCut S.n) ℓ ξ / affine ξ) =
      cutoff (levelCut S.n) ℓ * (fun ξ => (affine ξ)⁻¹) := by
    funext ξ
    rw [Pi.mul_apply,div_eq_mul_inv]
  rw [he]
  exact hh.mono (le_of_eq (by unfold divConstant;ring))

def signedDelta (δ : S.Shift) (i : Node S.n) :=
  SectionSix.paired (δ i.1 i.2.1) i.2.2

def model (δ : S.Shift) (i : Node S.n) (ξ : ℝ) :=
  phaseRatio S.v i.1 i.2.2 * P S.W S.v i.1 i.2.2 ξ *
    (1 + affine ξ * SectionSix.paired (δ i.1 i.2.1) i.2.2)

def Small (D : ℝ) (δ : S.Shift) :=
  ∀ ℓ r, ‖δ ℓ r‖ ≤ D * (1/(S.N:ℝ)^20) * (if ℓ=0 then 1 else 1/(S.n ℓ:ℝ))

theorem norm_signed (δ : S.Shift) (i : Node S.n) :
    ‖signedDelta S δ i‖ = ‖δ i.1 i.2.1‖ := by
  cases i with
  | mk ℓ r =>
    rcases r with ⟨r,τ⟩
    cases τ <;> simp [signedDelta,SectionSix.paired]

theorem scale_delta {c : ℝ} (hc : 0 ≤ c)
    (hδ : ∀ ℓ r, ‖δ ℓ r‖ ≤ c * (if ℓ=0 then 1 else 1/(S.n ℓ:ℝ)))
    (k : ℕ) (i : Node S.n) :
    dyad k * ‖signedDelta S δ i‖ ≤ c * S.N * (1+X S.n k i.1) := by
  have hn := S.real_pos
  have h1 : 1 ≤ (S.N:ℝ) := by linarith [S.real_large]
  have hx := S.X_pos k i.1
  have hk := dyad_pos k
  rw [norm_signed]
  apply (mul_le_mul_of_nonneg_left (hδ _ _) hk.le).trans
  by_cases hi : i.1 = 0
  · rw [if_pos hi,hi,X,S.n_zero,mul_one,mul_assoc c,mul_add,mul_one,mul_div_cancel₀ _ hn.ne']
    rw [mul_comm (dyad k)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn.le) hc
  · rw [if_neg hi,mul_one_div,mul_comm (dyad k),div_mul_eq_mul_div,mul_div_assoc]
    apply mul_le_mul (le_mul_of_one_le_right hc h1) _ hx.le (by positivity)
    exact le_add_of_nonneg_left zero_le_one

theorem disk_shift (h : S.DensityInputs J δ) {k : ℕ} (i : Node S.n)
    {x : ℝ} (hx : x ∈ Window k) {w : ℂ}
    (hw : w ∈ closedBall (x:ℂ) (dyad k/64)) :
    ‖rate w * signedDelta S δ i‖ ≤ 1+X S.n k i.1 := by
  have hn := S.real_pos
  have h1 : 1 ≤ (S.N:ℝ) := by linarith [S.real_large]
  have hh : 32*(1/(S.N:ℝ)^12 * S.N) ≤ 1 := by
    rw [one_div,inv_mul_eq_div,←mul_div_assoc]
    apply (div_le_one (by positivity)).mpr
    apply le_trans _ (pow_le_pow_right₀ h1 (by decide : 2 ≤ 12))
    nlinarith [S.real_large]
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (rate_disk hx hw).2 (norm_nonneg _)).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (scale_delta S (by positivity) h.shift k i)
    (by norm_num : (0:ℝ) ≤ 32)).trans
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (add_nonneg zero_le_one (S.X_pos _ _).le) hh

theorem disk_taylor (hD : 0 ≤ D) (hδ : Small S D δ) {k : ℕ} (i : Node S.n)
    {x : ℝ} (hx : x ∈ Window k) {w : ℂ}
    (hw : w ∈ closedBall (x:ℂ) (dyad k/64)) :
    ‖rate w * signedDelta S δ i‖ ≤ 32*D/(S.N:ℝ)^19*(1+X S.n k i.1) := by
  have hn := S.real_pos
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (rate_disk hx hw).2 (norm_nonneg _)).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (scale_delta S (by positivity) hδ k i)
    (by norm_num : (0:ℝ) ≤ 32)).trans
  exact le_of_eq (by field_simp)

#print axioms divCut_symbol
#print axioms disk_shift
end
end SectionEight
