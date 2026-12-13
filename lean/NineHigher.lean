import NineGrowth

/-!
# Summing the nonlinear difference

The full last-class symbol bound is multiplied by the higher-order
factor. The product vanishes outside the disjoint sampling classes.
For inputs in the ball of radius R, the Lipschitz bound for the
weighted error is C N¹⁰(2R+|z|²).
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

def cellLoss := 8192*bandConstant*16*2

theorem cellLoss_nonneg : 0 ≤ cellLoss := by
  have := bandConstant_pos
  unfold cellLoss
  positivity

def higherConstant (C : ℝ) := 2*cellLoss*changeConstant*C^2

theorem higherConstant_nonneg (C : ℝ) : 0 ≤ higherConstant C := by
  have := cellLoss_nonneg
  have := changeConstant_nonneg
  unfold higherConstant
  positivity

namespace Layout
variable (A : Layout) {u v : Profile} {D : ℝ} {z : ℂ}

/-- A common bound on the symbol multiplying the normalized site weights
controls the whole signed level. -/
theorem product_estimate {f : ℤ × Site → Profile} {k ℓ : ℕ} {τ : Bool}
    (hF : Normal (A.system.series f)) (hD : 0 ≤ D)
    (h : ∀ g : ℤ, ∀ m : Site, ∀ i : Node A.t.n, i.1 = ℓ → owner A.t m = some i →
      Symbol k (D/(1+|(g:ℝ)|)^2) (f (g,m))) (y : ℝ) :
    charge k y (group A.t (observe partition k y (A.system.series f)) ℓ τ) ≤
      cellLoss*A.C*A.N^5*(dyad k^4*D)*(1+X A.t.n k ℓ)*A.E k ℓ := by
  have hc := A.nonneg
  have hn := A.positive
  have he := A.levels.nonneg k ℓ
  have hb := Lattice.group_bound A.t (ℓ:=ℓ) (τ:=τ) (k:=k) partition_bands hF
    (D:=16*(2*A.C*A.N^5*A.E k ℓ)*D) (by positivity)
  have hh (p : ℤ × Fin (A.t.n ℓ)) :
      ∃ H : Site → Profile,
        Cost k (16*(2*A.C*A.N^5*A.E k ℓ)*D/(1+|(p.1:ℝ)|)^2)
          (fun m => owner A.t m = some (node A.t ℓ τ p.2)) H ∧
        ∀ m, owner A.t m = some (node A.t ℓ τ p.2) →
          A.system.series f (p.1,m) = wave p (H m) := by
    let i := node A.t ℓ τ p.2
    refine ⟨fun m => T A.η A.J A.U A.B A.scheme i m * f (p.1,m),?_,
      fun m _ => A.wave_series f ℓ τ p m⟩
    rw [mul_div_assoc]
    exact (A.sites.full A.levels A.one k i).mul (by positivity)
      (fun m hm => h _ _ i rfl hm)
  exact (charge_grid (hb hh y)).trans (le_of_eq (by unfold cellLoss;ring))

theorem higher_cost (hD : 0 ≤ D) (k ℓ : ℕ) (z : ℂ) :
    cellLoss*A.C*A.N^5*(dyad k^4*A.change k ℓ z D)*(1+X A.t.n k ℓ)*A.E k ℓ ≤
      cellLoss*changeConstant*A.C*A.N^10*A.factor z*D*A.wt k ℓ := by
  have hc := A.nonneg
  have hn := A.positive
  have hx := A.Xpos k ℓ
  have he := A.levels.nonneg k ℓ
  have hL := cellLoss_nonneg
  have hg := changeConstant_nonneg
  have hf := A.factor_nonneg z
  let L := cellLoss*changeConstant*A.C*A.N^6*A.factor z*D
  have h0 : 0 ≤ L := by unfold L;positivity
  calc
    _ = L*(dyad k^4*A.H ℓ)*(1+X A.t.n k ℓ)^2*Real.exp (X A.t.n k ℓ)*A.E k ℓ := by
      unfold L change
      ring
    _ ≤ L*(A.N^4*(1+X A.t.n k ℓ)^4)*(1+X A.t.n k ℓ)^2*Real.exp (X A.t.n k ℓ)*A.E k ℓ := by
      gcongr _ * ?_ * _ * _ * _
      exact A.mass_four _ _
    _ = _ := by unfold L wt levelWeight;ring

theorem higher_outside (z : ℂ) (u v : Profile) (k : ℕ) (y : ℝ) :
    Lattice.exterior A.t
      (observe partition k y (A.system.series (A.system.higherPart z u v))) = 0 := by
  apply Lattice.exterior_zero
  intro g m hm
  have he : A.system.series (A.system.higherPart z u v) (g,m) = 0 := by
    funext ξ
    change A.system.weight ξ (g,m) * System.remainder _
      (relError z g m) (A.scheme.lift u g m) (A.scheme.lift v g m) = 0
    rw [A.outside_zero u g hm,A.outside_zero v g hm,System.remainder,
      sub_self,sub_self,sub_self,mul_zero]
  simp [observe,he,probe,part,inverse]

/-- The nonlinear Lipschitz estimate holds for every pair in the
same ball. The constant depends only on the common symbol budget. -/
theorem higher_bound (hN : 32*samplingConstant ≤ A.N) (hz : ‖z‖ ≤ 1/4)
    (hu : Bound partition u A.radius) (hv : Bound partition v A.radius)
    (hd : Bound partition (u-v) D) :
    Bound partition (A.system.residual z u v)
      (higherConstant A.C*A.N^10*A.factor z*D) := by
  have hf := A.factor_nonneg z
  have hD := hd.nonneg
  have hL := cellLoss_nonneg
  have hg := changeConstant_nonneg
  have hc := A.nonneg
  have hF := System.normal_higher (S:=A.system) A.cont hu hv hz
  rw [←System.total_higher (S:=A.system) A.cont hu hv hz]
  apply (A.grid_bound hF
    (D:=cellLoss*changeConstant*A.C*A.N^10*A.factor z*D) (by positivity)
    (E:=0) le_rfl _ _).mono
  · exact le_of_eq (by unfold higherConstant;ring)
  · intro k y
    rw [A.higher_outside]
    simp [charge]
  · intro k y ℓ τ
    apply (A.product_estimate hF (A.change_nonneg k ℓ z hD) _ y).trans
      (A.higher_cost hD k ℓ z)
    rintro g m i rfl hm
    exact A.higher_symbol hN hz hu hv hd k g hm

end Layout

#print axioms Layout.product_estimate
#print axioms Layout.higher_bound
end
end SectionNine
