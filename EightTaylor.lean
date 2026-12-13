import EightBase

/-!
# Taylor error after rounding the integer site

The disk estimate controls the exponent by 1+K/n independently of D.
The sharper displacement bound supplies an additional N⁻¹⁹ before
squaring. Cauchy's formula retains this gain through four derivatives.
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

theorem exp_error (z : ℂ) :
    ‖Complex.exp z - 1 - z‖ ≤ 3 * ‖z‖^2 * Real.exp ‖z‖ := by
  have he := Real.one_le_exp (norm_nonneg z)
  by_cases h : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 3)).trans
        (le_mul_of_one_le_right (by positivity) he))
  have h0 : 1 ≤ ‖z‖ := le_of_not_ge h
  have h1 := le_self_pow₀ h0 (by decide : (2:ℕ) ≠ 0)
  have h2 := (le_mul_of_one_le_right (sq_nonneg ‖z‖) he)
  have h3 := le_mul_of_one_le_left (Real.exp_pos ‖z‖).le (h0.trans h1)
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [norm_one]
  linarith [Complex.norm_exp_le_exp_norm z]

def defect (e : ℝ) (z : ℂ) := (↑(1+e):ℂ) * Complex.exp z - (1+z)

theorem defect_bound (e : ℝ) (z : ℂ) :
    ‖defect e z‖ ≤ (|e| + 3*‖z‖^2) * Real.exp ‖z‖ := by
  have he : defect e z =
      (e:ℂ)*Complex.exp z + (Complex.exp z - 1 - z) := by
    unfold defect
    push_cast
    ring
  rw [he,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (Complex.norm_exp_le_exp_norm _) (abs_nonneg _))
    (exp_error z)

def rawFactor (D : ℝ) := (10+3*(32*D)^2)*Real.exp 1

theorem rawFactor_pos (D : ℝ) : 0 < rawFactor D := by unfold rawFactor;positivity

theorem raw_bound {N X e : ℝ} {z : ℂ} (hn : 1 ≤ N) (hx : 0 ≤ X)
    (he : |e| ≤ 10/N^300) (hz : ‖z‖ ≤ 1+X)
    (hd : ‖z‖ ≤ 32*D/N^19*(1+X)) :
    ‖defect e z‖ ≤ rawFactor D/N^38*(1+X)^2*Real.exp X := by
  have hp : 0 < N := zero_lt_one.trans_le hn
  have hg : 10/N^300 ≤ 10/N^38 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hn (by decide))
  have hh := (he.trans hg).trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_right hx) (n:=2)))
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
    (by norm_num : (0:ℝ) ≤ 3)
  have h3 := Real.exp_le_exp.mpr hz
  rw [Real.exp_add] at h3
  exact (defect_bound e z).trans ((mul_le_mul (add_le_add hh h2) h3
    (Real.exp_pos _).le (by positivity)).trans (le_of_eq (by unfold rawFactor;ring)))

def errorProfile (s : S.Signs) (δ : S.Shift) (i : Node S.n) (ξ : ℝ) :=
  defect (rounding S s i) (affine ξ * signedDelta S δ i)

theorem defect_symbol (h : S.DensityInputs J δ) (hD : 0 ≤ D) (hδ : Small S D δ)
    (s : S.Signs) (k : ℕ) (i : Node S.n) :
    Symbol k (loss * (rawFactor D/(S.N:ℝ)^38*(1+X S.n k i.1)^2*Real.exp (X S.n k i.1)))
      (errorProfile S s δ i) := by
  let f (w : ℂ) := defect (rounding S s i) (rate w * signedDelta S δ i)
  have hf : DifferentiableOn ℂ f domain := by
    have hh := (rate_diff.differentiableOn (s:=domain)).mul_const (signedDelta S δ i)
    exact (hh.cexp.const_mul _).sub (hh.const_add _)
  have hn := S.real_pos
  have hr := rawFactor_pos D
  have he : errorProfile S s δ i = trace f := by
    funext ξ
    simp only [errorProfile,trace,f,rate_affine]
  rw [he]
  apply ComplexBand.symbol hf (by positivity)
  intro x hx w hw
  exact raw_bound (by linarith [S.real_large]) (S.X_pos _ _).le (rounding_bound S s i)
    (disk_shift S h i hx hw) (disk_taylor S hD hδ i hx hw)

theorem linear_symbol (h : S.DensityInputs J δ) (k : ℕ) (i : Node S.n) :
    Symbol k (loss*(2*(1+X S.n k i.1)))
      (fun ξ => 1+affine ξ*signedDelta S δ i) := by
  let f (w : ℂ) := 1 + rate w * signedDelta S δ i
  have hf : DifferentiableOn ℂ f domain :=
    ((rate_diff.differentiableOn (s:=domain)).mul_const _).const_add _
  have hx := S.X_pos k i.1
  have he : (fun ξ => 1+affine ξ*signedDelta S δ i) = trace f := by
    funext ξ
    simp only [trace,f,rate_affine]
  rw [he]
  apply ComplexBand.symbol hf (by positivity)
  intro x hx' w hw
  unfold f
  apply (norm_add_le _ _).trans
  rw [norm_one]
  linarith [disk_shift S h i hx' hw]

#print axioms defect_symbol
#print axioms linear_symbol
end
end SectionEight
