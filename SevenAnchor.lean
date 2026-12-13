import EightBase

/-!
# The anchor estimate on the real line

The exact anchor symbol is the principal symbol times the exponential
of the signed displacement and a rounding factor. The first-order
error has size N⁻¹⁹ before multiplication by the principal symbol.
The scaled derivatives of that symbol cost at most N⁵. The level
envelope absorbs the remaining frequency dependence.
-/

namespace SectionSeven

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open SectionNine
open SectionFive (Scale)
open SectionFive.Scale (dominantFactor dominantFactor_positive)
open SectionEight (Small signedDelta disk_shift disk_taylor)
open SectionFive.Scale (derivativeFactor derivativeFactor_pos budgetFactor budgetFactor_pos)
open SectionSeven.SiteFactor (rounding rounding_bound anchor_identity)
open SectionNine.ComplexBand (rate domain trace loss rate_disk rate_diff loss_pos)
open Metric

variable (S : Scale) {s : S.Signs} {J D : ℝ} {δ : S.Shift}

def perturbation (e : ℝ) (z : ℂ) := (↑(1+e):ℂ)*Complex.exp z - 1

theorem perturbation_bound (e : ℝ) (z : ℂ) :
    ‖perturbation e z‖ ≤ (|e|+3*‖z‖)*Real.exp ‖z‖ := by
  have he : perturbation e z = (e:ℂ)*Complex.exp z + (Complex.exp z-1) := by
    unfold perturbation
    push_cast
    ring
  rw [he,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply add_le_add (mul_le_mul_of_nonneg_left (Complex.norm_exp_le_exp_norm _) (abs_nonneg _))
  apply (exp_bound (le_refl ‖z‖)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (by linarith [Real.one_le_exp (norm_nonneg z)]) (norm_nonneg _)

def perturbationFactor (D : ℝ) := loss*(10+3*(32*D))*Real.exp 1

theorem perturbationFactor_pos (hD : 0 ≤ D) : 0 < perturbationFactor D := by
  have := loss_pos
  unfold perturbationFactor
  positivity

def deviation (s : S.Signs) (δ : S.Shift) (i : Node S.n) (ξ : ℝ) :=
  perturbation (rounding S s i) (affine ξ * signedDelta S δ i)

theorem deviation_symbol (h : S.DensityInputs J δ) (hD : 0 ≤ D) (hδ : Small S D δ)
    (s : S.Signs) (k : ℕ) (i : Node S.n) :
    Symbol k (perturbationFactor D/(S.N:ℝ)^19*(1+X S.n k i.1)*Real.exp (X S.n k i.1))
      (deviation S s δ i) := by
  let f (w : ℂ) := perturbation (rounding S s i) (rate w*signedDelta S δ i)
  have hf : DifferentiableOn ℂ f domain := by
    have hh := rate_diff.differentiableOn (s:=domain)
    exact (((hh.mul_const _).cexp.const_mul _).sub_const _)
  have he : deviation S s δ i = trace f := by
    funext ξ
    simp only [deviation,trace,f,SectionEight.rate_affine]
  have hn := S.real_pos
  have hx := S.X_pos k i.1
  have hg := loss_pos
  rw [he]
  let M := (10+3*(32*D))/(S.N:ℝ)^19*(1+X S.n k i.1)*Real.exp (1+X S.n k i.1)
  have hm : 0 ≤ M := by unfold M;positivity
  refine (ComplexBand.symbol hf hm ?_).mono ?_
  · intro x hx' w hw
    apply (perturbation_bound _ _).trans
    apply mul_le_mul _ (Real.exp_le_exp.mpr (disk_shift S h i hx' hw))
      (Real.exp_pos _).le (by positivity)
    have hs := (rounding_bound S s i).trans
      (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (pow_le_pow_right₀ S.N_one (by decide : 19 ≤ 300)))
    have ht := hs.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right hx.le))
    exact (add_le_add ht (mul_le_mul_of_nonneg_left (disk_taylor S hD hδ i hx' hw)
      (by norm_num : (0:ℝ) ≤ 3))).trans (le_of_eq (by ring))
  · unfold perturbationFactor M
    rw [Real.exp_add]
    exact le_of_eq (by ring)

def anchorFactor (D : ℝ) :=
  16*derivativeFactor*perturbationFactor D*budgetFactor 5 1

theorem anchorFactor_pos (hD : 0 ≤ D) : 0 < anchorFactor D :=
  mul_pos (mul_pos (mul_pos (by norm_num) derivativeFactor_pos)
    (perturbationFactor_pos hD)) (budgetFactor_pos _ _)

theorem deviation_cost (hD : 0 ≤ D) {k : ℕ} (ℓ : ℕ) {ξ : ℝ} (hξ : ξ ∈ Window k) :
    16*(derivativeFactor*(S.N:ℝ)^5*(1+X S.n k ℓ)^4*S.peak ℓ ξ)*
      (perturbationFactor D/(S.N:ℝ)^19*(1+X S.n k ℓ)*Real.exp (X S.n k ℓ)) ≤
      anchorFactor D/(S.N:ℝ)^14*S.E k ℓ := by
  have hL : (↑(5:ℕ):ℝ)+1+20 ≤ S.loss ℓ := by
    push_cast
    linarith [S.loss_lower ℓ,S.log_large]
  have hn := S.real_pos
  have hd := derivativeFactor_pos
  have hg := perturbationFactor_pos hD
  have hx := S.X_pos k ℓ
  have hs := S.peak_budget 5 (by norm_num : (0:ℝ) ≤ 1) hL hξ
  rw [one_mul] at hs
  have hu := (mul_le_mul_of_nonneg_left (S.peak_le_sqrt ℓ ξ)
    (by positivity : 0 ≤ (1+X S.n k ℓ)^5*Real.exp (X S.n k ℓ))).trans hs
  let L := 16*derivativeFactor*perturbationFactor D/(S.N:ℝ)^14
  have hl : 0 ≤ L := by unfold L;positivity
  calc
    _ = L*((1+X S.n k ℓ)^5*Real.exp (X S.n k ℓ)*S.peak ℓ ξ) := by
      unfold L
      field_simp
    _ ≤ L*(budgetFactor 5 1*S.E k ℓ) := mul_le_mul_of_nonneg_left hu hl
    _ = _ := by unfold L anchorFactor;ring


theorem anchor_difference (h : S.DensityInputs J δ) (hs : S.Balanced s)
    (hD : 0 ≤ D) (hδ : Small S D δ) (k : ℕ) (i : Node S.n) :
    Symbol k (anchorFactor D/(S.N:ℝ)^14*S.E k i.1)
      (T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i
        ((S.tree s).grid.anchor i) - main S.W S.v (sampling (S.tree s) S.v) i) := by
  have he : T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i
        ((S.tree s).grid.anchor i) - main S.W S.v (sampling (S.tree s) S.v) i =
      fun ξ => phaseRatio S.v i.1 i.2.2 *
        (P S.W S.v i.1 i.2.2 * deviation S s δ i) ξ := by
    rw [anchor_identity S h hs]
    funext ξ
    rw [Pi.sub_apply,main,←phaseRatio_eq]
    simp only [Pi.mul_apply,deviation,perturbation,signedDelta,exponential]
    ring
  rw [he]
  have ht := deviation_symbol S h hD hδ s k i
  have hp : Symbol k (anchorFactor D/(S.N:ℝ)^14*S.E k i.1)
      (P S.W S.v i.1 i.2.2 * deviation S s δ i) := by
    refine ⟨(S.P_smooth _ _).mul ht.smooth,fun ξ hξ => ?_⟩
    exact ((S.P_scaled h.schedule i.1 i.2.2 hξ).mul (ht.atPoint hξ)
      (S.P_smooth _ _) ht.smooth).mono (deviation_cost S hD i.1 hξ)
  simpa only [phaseRatio_norm,one_mul] using hp.const_mul (phaseRatio S.v i.1 i.2.2)

theorem anchor_bound (h : S.DensityInputs J δ) (hs : S.Balanced s)
    (hD : 0 ≤ D) (hδ : Small S D δ) (k : ℕ) (i : Node S.n) :
    Symbol k ((anchorFactor D+dominantFactor)*(S.N:ℝ)^5*S.E k i.1)
      (T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i
        ((S.tree s).grid.anchor i)) := by
  have hp : Symbol k (dominantFactor*(S.N:ℝ)^5*S.E k i.1)
      (main S.W S.v (sampling (S.tree s) S.v) i) := by
    have hm := (S.P_principal h.schedule k i.1 i.2.2).const_mul
      (phaseRatio S.v i.1 i.2.2)
    rw [phaseRatio_norm,one_mul,phaseRatio_eq (S.tree s) S.v i] at hm
    exact hm
  have hd := (anchor_difference S h hs hD hδ k i).add hp
  rw [sub_add_cancel] at hd
  have hh := (anchorFactor_pos hD).le
  have hg : anchorFactor D/(S.N:ℝ)^14 ≤ anchorFactor D*(S.N:ℝ)^5 :=
    (div_le_self hh (one_le_pow₀ S.N_one)).trans
      (le_mul_of_one_le_right hh (one_le_pow₀ S.N_one))
  apply hd.mono
  rw [add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hg (S.E_pos _ _).le) le_rfl

#print axioms anchor_difference
#print axioms anchor_bound
end
end SectionSeven
