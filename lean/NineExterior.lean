import NineInitial

/-!
# The zero-input error outside the hierarchy

The translation by g is kept in the phase. The one-point grid estimate
then applies with n=1, so no derivatives of that phase are needed.
The outside-symbol bound of Section 7 supplies the remaining K⁻⁵.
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

def outsideLoss := ComplexBand.loss * (2*16)
def outsideConstant (C : ℝ) := 8192*bandConstant*16*C*outsideLoss*2

theorem outsideLoss_nonneg : 0 ≤ outsideLoss :=
  mul_nonneg ComplexBand.loss_pos.le (by norm_num)

theorem outsideConstant_nonneg {C : ℝ} (h : 0 ≤ C) : 0 ≤ outsideConstant C := by
  have := bandConstant_pos
  have := outsideLoss_nonneg
  unfold outsideConstant
  positivity

theorem grid_single {ψ : Family} {C D y : ℝ} {k : ℕ}
    (hp : Bands ψ C) (hD : 0 ≤ D) (F : ℤ → ℂ) (hs : Summable F)
    (hf : ∀ g : ℤ, ‖F g‖ ≤
      1024*C*(D/(1+|(g:ℝ)|)^2)*dyad k/(1+dyad k*|y-g|)^4) :
    (1+|y|)^2 * ‖∑' g, F g‖ ≤ 8192*C*D*(1+dyad k) := by
  have hh : Summable (fun p : ℤ × Fin 1 => F p.1) :=
    hs.comp_injective (i:=Prod.fst) (by
      intro p q h
      exact Prod.ext h (Subsingleton.elim p.2 q.2))
  have he : (∑' p : ℤ × Fin 1, F p.1) = ∑' g, F g := by
    rw [hh.tsum_prod]
    apply tsum_congr
    intro g
    rw [tsum_fintype,Fintype.sum_unique]
  have hu := grid_of_row (k:=k) (y:=y) hp hD (fun p : ℤ × Fin 1 => F p.1)
    (fun p => by simpa [grid] using hf p.1)
  simpa only [he,Nat.cast_one,div_one] using hu

namespace Layout
variable (A : Layout) {z : ℂ} {C₀ : ℝ}

def outerRow (z : ℂ) (k : ℕ) (y : ℝ) (g : ℤ) :=
  ∑' m : Site, {m | owner A.t m = none}.indicator
    (fun m => observe partition k y (A.initial z) (g,m)) m

theorem outer_sum (hz : ‖z‖ ≤ 1/4) (k : ℕ) (y : ℝ) :
    HasSum (A.outerRow z k y) (Lattice.exterior A.t (observe partition k y (A.initial z))) := by
  have hh := ((A.initial_normal hz).probe_sum partition_bands k y).summable.indicator
    {j : ℤ × Site | owner A.t j.2 = none}
  apply hh.hasSum.prod_fiberwise
  intro g
  exact (hh.prod_factor g).hasSum

theorem outer_formula (z : ℂ) (k : ℕ) (y : ℝ) (g : ℤ) :
    A.outerRow z k y g =
      ∑' m : Site, {m | owner A.t m = none}.indicator
        (fun m => probe partition
          (SectionSeven.outside A.η A.J A.U A.B m * A.system.equationPart z 0 (g,m))
            k (y-g)) m := by
  unfold outerRow
  apply tsum_congr
  intro m
  have he : A.initial z (g,m) =
      modulate g 1 (SectionSeven.outside A.η A.J A.U A.B m * A.system.equationPart z 0 (g,m)) := by
    funext ξ
    change phase g ξ * SectionSeven.outside A.η A.J A.U A.B m ξ *
      A.system.equationPart z 0 (g,m) ξ =
      1*phase g ξ * (SectionSeven.outside A.η A.J A.U A.B m ξ *
        A.system.equationPart z 0 (g,m) ξ)
    ring
  by_cases hm : owner A.t m = none
  · simp only [indicator_of_mem (show m ∈ {m | owner A.t m = none} from hm),
      observe,he,probe_modulate,one_mul]
  · simp [Set.indicator,hm]

theorem outside_symbol (hz : ‖z‖ ≤ 1/4) (k : ℕ) (g : ℤ) (m : Site) :
    Symbol k (outsideLoss*‖z‖^2/(1+|(g:ℝ)|)^2) (A.system.equationPart z 0 (g,m)) := by
  rw [System.equationPart_zero]
  apply (ComplexBand.origin_symbol A.pos k _).mono
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (error_decay hz g m)
    (by norm_num : (0:ℝ) ≤ 2)) ComplexBand.loss_pos.le).trans
      (le_of_eq (by unfold outsideLoss;ring))

theorem exterior_bound (hC : 0 ≤ C₀)
    (he : Exterior A.t A.η A.J A.U A.N A.B C₀)
    (hz : ‖z‖ ≤ 1/4) (k : ℕ) (y : ℝ) :
    charge k y (Lattice.exterior A.t (observe partition k y (A.initial z))) ≤
      outsideConstant C₀*A.N*‖z‖^2 := by
  have hn := A.positive
  have hk := dyad_pos k
  have hb := bandConstant_pos
  have hl := outsideLoss_nonneg
  have hs := A.outer_sum hz k y
  rw [←hs.tsum_eq]
  let D := 16*(C₀*A.N/dyad k^5)*(outsideLoss*‖z‖^2)
  have hd : 0 ≤ D := by unfold D;positivity
  have hf (g : ℤ) : ‖A.outerRow z k y g‖ ≤
      1024*bandConstant*(D/(1+|(g:ℝ)|)^2)*dyad k/(1+dyad k*|y-g|)^4 := by
    rw [A.outer_formula,show D/(1+|(g:ℝ)|)^2 =
      16*(C₀*A.N/dyad k^5)*(outsideLoss*‖z‖^2/(1+|(g:ℝ)|)^2) by unfold D;ring]
    exact ((he k).mul (by positivity) (fun m _ => A.outside_symbol hz k g m)).kernel
      partition_bands _
  apply (charge_grid (grid_single partition_bands hd _ hs.summable hf)).trans
  calc
    _ ≤ dyad k^4*(8192*bandConstant*D*(2*dyad k)) := by
      have h : 1+dyad k ≤ 2*dyad k := by linarith [dyad_one k]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
        (by positivity)
    _ = _ := by unfold D outsideConstant;field_simp

end Layout

#print axioms Layout.exterior_bound
end
end SectionNine
