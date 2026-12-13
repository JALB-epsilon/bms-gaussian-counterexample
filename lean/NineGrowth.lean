import NineLinear
import NineRemainder

/-!
# Growth of the nonlinear change at a grid point

Write L for the constant in the sample estimate. Each displacement
has size at most L times the level weight and the profile radius.
If 32L ≤ N, the exponential is bounded by exp(1+K/n). Section 7
supplies the corresponding summable weight.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open AtomicMellin (Sites Units₅ step step_pos padicZ reflect rho)
open ContinuousMellin (Site Samples)
open Metric
open scoped AtomicMellin
open AtomicMellin (siteWeight displacement base_five_bound padicZ_lower_bound)
open ContinuousMellin (attenuation offset cellWeight relError s twist Q siteSymbol frequencySum)

open SectionSix (Tree)
open SectionFive (Scale)
open SectionSeven (Cost X Dominant SiteBounds Exterior T P sampling main adjusted envelope levelWeight)
open MellinSampling (grid inverse phase)
open Lattice (node observe group)

def changeConstant := ComplexBand.loss * (3*Real.exp 1) *
  (32*samplingConstant+16)*samplingConstant

theorem changeConstant_nonneg : 0 ≤ changeConstant := by
  have := ComplexBand.loss_pos
  have := samplingConstant_nonneg
  unfold changeConstant
  positivity

theorem error_uniform {z : ℂ} (hz : ‖z‖ ≤ 1/4) (g : ℤ) (m : Site) :
    ‖relError z g m‖ ≤ 16*‖z‖^2 :=
  (ContinuousMellin.relError_uniform hz g m).trans (mul_le_of_le_one_right
    (by positivity) (pow_le_one₀ (ContinuousMellin.attenuation_nonneg _)
      (ContinuousMellin.attenuation_le_one _)))

namespace Layout
variable (A : Layout) {u v : Profile} {D : ℝ} {z : ℂ}

def radius := 1/A.N^20
def factor (z : ℂ) := A.radius + A.radius + ‖z‖^2

def growth (k ℓ : ℕ) := 32*dyad k*(samplingConstant*A.H ℓ*A.radius)

def change (k ℓ : ℕ) (z : ℂ) (D : ℝ) :=
  changeConstant*A.N*(1+X A.t.n k ℓ)*Real.exp (X A.t.n k ℓ)*A.H ℓ*A.factor z*D

theorem radius_pos : 0 < A.radius := one_div_pos.mpr (pow_pos A.positive _)

theorem factor_nonneg (z : ℂ) : 0 ≤ A.factor z :=
  add_nonneg (add_nonneg A.radius_pos.le A.radius_pos.le) (sq_nonneg _)

theorem change_nonneg (k ℓ : ℕ) (z : ℂ) (hD : 0 ≤ D) : 0 ≤ A.change k ℓ z D := by
  have := A.Xpos k ℓ
  have := A.Hpos ℓ
  have := A.factor_nonneg z
  have := A.positive
  have := changeConstant_nonneg
  unfold change
  positivity

theorem growth_le (k ℓ : ℕ) :
    A.growth k ℓ ≤ 32*samplingConstant*A.N*(1+X A.t.n k ℓ)*A.radius := by
  have hr := A.radius_pos
  have hs := samplingConstant_nonneg
  calc
    _ = 32*samplingConstant*(dyad k*A.H ℓ)*A.radius := by unfold growth;ring
    _ ≤ 32*samplingConstant*(A.N*(1+X A.t.n k ℓ))*A.radius :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (A.mass_one _ _) (by positivity)) hr.le
    _ = _ := by ring

theorem growth_small (hN : 32*samplingConstant ≤ A.N) (k ℓ : ℕ) :
    A.growth k ℓ ≤ 1+X A.t.n k ℓ := by
  have hn := A.positive
  have hr := A.radius_pos
  have hx := A.Xpos k ℓ
  apply (A.growth_le k ℓ).trans
  rw [mul_right_comm]
  apply mul_le_of_le_one_left (by positivity)
  rw [radius,mul_one_div]
  exact (div_le_one (by positivity)).2
    ((mul_le_mul_of_nonneg_right hN hn.le).trans
      ((sq A.N).symm.le.trans (pow_le_pow_right₀ A.one (by decide))))

theorem growth_error (k ℓ : ℕ) (hz : ‖z‖ ≤ 1/4) (g : ℤ) (m : Site) :
    A.growth k ℓ+‖relError z g m‖ ≤
      (32*samplingConstant+16)*A.N*(1+X A.t.n k ℓ)*A.factor z := by
  have hs := samplingConstant_nonneg
  have hn := A.positive
  have hx := A.Xpos k ℓ
  have hr := A.radius_pos
  have h1 : A.radius ≤ A.factor z := by unfold factor;linarith [sq_nonneg ‖z‖]
  have h2 : ‖z‖^2 ≤ A.factor z := by unfold factor;linarith
  have h3 : 16 ≤ 16*A.N*(1+X A.t.n k ℓ) :=
    (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 16) A.one).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hx.le))
  rw [add_mul,add_mul,add_mul]
  exact add_le_add ((A.growth_le k ℓ).trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
    ((error_uniform hz g m).trans (mul_le_mul h3 h2 (by positivity) (by positivity)))

theorem lifted_radius (hu : Bound partition u A.radius) (g : ℤ) {i : Node A.t.n}
    {m : Site} (hm : owner A.t m = some i) :
    ‖A.scheme.lift u g m‖ ≤ samplingConstant*A.H i.1*A.radius := by
  have := samplingConstant_nonneg
  have := A.Hpos i.1
  have := A.radius_pos
  exact (A.class_bound hu g i hm).trans
    (div_le_self (by positivity) (one_le_pow₀ (by simp)))

theorem lifted_difference (hu : Continuous u) (hv : Continuous v)
    (hd : Bound partition (u-v) D) (g : ℤ) {i : Node A.t.n}
    {m : Site} (hm : owner A.t m = some i) :
    ‖A.scheme.lift u g m - A.scheme.lift v g m‖ ≤
      samplingConstant*A.H i.1*D/(1+|(g:ℝ)|)^2 := by
  simpa only [A.scheme.lift_sub hu hv,Pi.sub_apply] using A.class_bound hd g i hm

/-- The estimate of the higher part keeps one factor of the decay in g.
The remaining level weight controls the factor K⁴. -/
theorem higher_symbol (hN : 32*samplingConstant ≤ A.N) (hz : ‖z‖ ≤ 1/4)
    (hu : Bound partition u A.radius) (hv : Bound partition v A.radius)
    (hd : Bound partition (u-v) D) (k : ℕ) (g : ℤ) {i : Node A.t.n} {m : Site}
    (hm : owner A.t m = some i) :
    Symbol k (A.change k i.1 z D/(1+|(g:ℝ)|)^2) (A.system.higherPart z u v (g,m)) := by
  have hb := ComplexBand.higher_symbol A.pos k (relError z g m)
    (A.lifted_radius hu g hm) (A.lifted_radius hv g hm)
    (le_rfl : 32*dyad k*(samplingConstant*A.H i.1*A.radius) ≤ A.growth k i.1)
  have hs := samplingConstant_nonneg
  have hl := ComplexBand.loss_pos
  have hx := A.Xpos k i.1
  have hh := A.Hpos i.1
  have hf := A.factor_nonneg z
  have hn := A.positive
  have hD := hd.nonneg
  have hg : 0 ≤ A.growth k i.1 := by
    have := dyad_pos k
    have := A.radius_pos
    unfold growth
    positivity
  apply hb.mono
  have he := Real.exp_le_exp.mpr (A.growth_small hN k i.1)
  rw [Real.exp_add] at he
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3))
      (A.growth_error k i.1 hz g m) (by positivity) (by positivity))
      (A.lifted_difference hu.cont hv.cont hd g hm) (norm_nonneg _) (by positivity)) hl.le).trans
  exact le_of_eq (by unfold change changeConstant;ring)

end Layout

#print axioms Layout.higher_symbol
end
end SectionNine
