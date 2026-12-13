import NineHigher

/-!
# The initial error on last classes

At zero input the sample vanishes. Only the relative weight error
divided by the affine frequency remains. The extra inverse square
of the representative supplies the four powers of band decay.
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

theorem attenuation_decay (g : ℤ) : attenuation g ≤ 1/(1+|(g:ℝ)|) := by
  by_cases hg : 0 ≤ g
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hg
    rw [attenuation,if_pos hg,zpow_neg,zpow_natCast,←one_div,Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)]
    apply one_div_le_one_div_of_le (by positivity)
    have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 4) n
    norm_num at hh
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · rw [attenuation,if_neg hg]
    positivity

theorem error_decay {z : ℂ} (hz : ‖z‖ ≤ 1/4) (g : ℤ) (m : Site) :
    ‖relError z g m‖ ≤ 16 * ‖z‖^2 / (1+|(g:ℝ)|)^2 := by
  apply (ContinuousMellin.relError_uniform hz g m).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (ContinuousMellin.attenuation_nonneg g) (attenuation_decay g) 2)
    (by positivity : 0 ≤ 16*‖z‖^2)).trans
  rw [div_pow,one_pow,mul_one_div]

theorem class_decay (t : Tree) {z : ℂ} (hz : ‖z‖ ≤ 1/4) (g : ℤ)
    {i : Node t.n} {m : Site} (hm : owner t m = some i) :
    ‖relError z g m‖ ≤ 1600 * ‖z‖^2 / (t.M i.1)^2 / (1+|(g:ℝ)|)^2 := by
  have ht : t.M i.1 / 10 ≤ ‖(m.val:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact t.outer_large ((owner_some t i m).1 hm).1
  have hp := t.positive i.1
  apply (ContinuousMellin.relError_bound hz g m).trans
  have ha := ContinuousMellin.attenuation_nonneg g
  have hd := div_le_div₀
    (by positivity : 0 ≤ 1/(1+|(g:ℝ)|)*‖z‖)
    (mul_le_mul_of_nonneg_right (attenuation_decay g) (norm_nonneg z))
    (by positivity) ht
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2)
    (by norm_num : (0:ℝ) ≤ 16)).trans
  exact le_of_eq (by field_simp;ring)

theorem System.equationPart_zero (S : System) (z : ℂ) (g : ℤ) (m : Site) :
    S.equationPart z 0 (g,m) = fun ξ => relError z g m / s S.J (step 5 S.J) ξ := by
  funext ξ
  simp [equationPart,Scheme.lift_zero,bracket]

def initialLoss := ComplexBand.loss * (2*1600)

theorem initialLoss_nonneg : 0 ≤ initialLoss :=
  mul_nonneg ComplexBand.loss_pos.le (by norm_num)

namespace Layout
variable (A : Layout) {z : ℂ}

def initial (z : ℂ) := A.system.series (A.system.equationPart z 0)

theorem initial_normal (hz : ‖z‖ ≤ 1/4) : Normal (A.initial z) :=
  System.normal_equation (S:=A.system) A.cont (Bound.zero _ (le_refl 0)) hz

theorem initial_symbol (hz : ‖z‖ ≤ 1/4) (k : ℕ) (g : ℤ)
    {i : Node A.t.n} {m : Site} (hm : owner A.t m = some i) :
    Symbol k (initialLoss * ‖z‖^2 / (A.t.M i.1)^2 / (1+|(g:ℝ)|)^2)
      (A.system.equationPart z 0 (g,m)) := by
  rw [System.equationPart_zero]
  apply (ComplexBand.origin_symbol A.pos k _).mono
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (class_decay A.t hz g hm)
    (by norm_num : (0:ℝ) ≤ 2)) ComplexBand.loss_pos.le).trans
      (le_of_eq (by unfold initialLoss;ring))

theorem width_power (k ℓ : ℕ) :
    dyad k ^ 4 / (A.t.M ℓ)^2 ≤ (1+X A.t.n k ℓ)^4 := by
  have hn := A.npos ℓ
  have hh : (A.t.n ℓ:ℝ)^4 ≤ (A.t.M ℓ)^2 := by
    rw [show 4 = 2*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (A.width ℓ) _
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hh).trans
  rw [←div_pow]
  exact pow_le_pow_left₀ (A.Xpos k ℓ).le (le_add_of_nonneg_left zero_le_one) _

theorem initial_group (hz : ‖z‖ ≤ 1/4) (k : ℕ) (y : ℝ) (ℓ : ℕ) (τ : Bool) :
    charge k y (group A.t (observe partition k y (A.initial z)) ℓ τ) ≤
      cellLoss*A.C*A.N^5*initialLoss*‖z‖^2*A.wt k ℓ := by
  have hc := A.nonneg
  have hn := A.positive
  have hx := A.Xpos k ℓ
  have he := A.levels.nonneg k ℓ
  have hl := cellLoss_nonneg
  have hh := initialLoss_nonneg
  have hg : 0 ≤ initialLoss*‖z‖^2/(A.t.M ℓ)^2 := by positivity
  apply (A.product_estimate (f:=A.system.equationPart z 0)
    (A.initial_normal hz) hg _ y).trans
  · let L := cellLoss*A.C*A.N^5*initialLoss*‖z‖^2
    have h0 : 0 ≤ L := by unfold L;positivity
    calc
      _ = L*((dyad k ^ 4 / (A.t.M ℓ)^2)*(1+X A.t.n k ℓ)*A.E k ℓ) := by unfold L;ring
      _ ≤ L*((1+X A.t.n k ℓ)^4*(1+X A.t.n k ℓ)*A.E k ℓ) := by
        gcongr
        exact A.width_power _ _
      _ ≤ _ := by
        rw [←pow_succ]
        exact mul_le_mul_of_nonneg_left (A.wt_power (by decide : 5 ≤ 6) _ _) h0
  · rintro g m i rfl hm
    exact A.initial_symbol hz k g hm

end Layout

#print axioms Layout.initial_group
end
end SectionNine
