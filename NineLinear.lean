import NineSampling

/-!
# Linear error on the real line

The three errors are the cutoff defect, the shifted copies, and the
difference between the actual and principal coefficients. Their sum
is estimated on one signed level and then on all levels in one band.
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

def gridLoss := 8192*bandConstant*samplingConstant

theorem gridLoss_nonneg : 0 ≤ gridLoss :=
  mul_nonneg (mul_nonneg (by norm_num) bandConstant_pos.le) samplingConstant_nonneg

def linearLoss := multConstant bandConstant + 3*gridLoss

theorem linearLoss_nonneg : 0 ≤ linearLoss :=
  add_nonneg (multConstant_nonneg bandConstant_pos.le)
    (mul_nonneg (by norm_num) gridLoss_nonneg)

def linearConstant (C : ℝ) := 2*linearLoss*C^2

theorem linearConstant_nonneg (C : ℝ) : 0 ≤ linearConstant C :=
  mul_nonneg (mul_nonneg (by norm_num) linearLoss_nonneg) (sq_nonneg _)

namespace Layout

variable (A : Layout) {u : Profile} {D : ℝ}

theorem wt_power {i : ℕ} (hi : i ≤ 6) (k ℓ : ℕ) :
    (1 + X A.t.n k ℓ)^i * A.E k ℓ ≤ A.wt k ℓ := by
  have hx := A.Xpos k ℓ
  apply mul_le_mul_of_nonneg_right _ (A.levels.nonneg _ _)
  exact (pow_le_pow_right₀ (le_add_of_nonneg_right hx.le) hi).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hx.le))

theorem small_power {i : ℕ} (hi : i ≤ 100) :
    A.C/A.N^100 ≤ A.C/A.N^i :=
  div_le_div_of_nonneg_left A.nonneg (pow_pos A.positive _)
    (pow_le_pow_right₀ A.one hi)

theorem linear_grid_cost {k ℓ : ℕ} {R M : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hM : M ≤ R/A.N^14*A.E k ℓ) :
    dyad k^4*(8192*bandConstant*(M*(samplingConstant*A.H ℓ*D))*(1+X A.t.n k ℓ)) ≤
      gridLoss*R/A.N^10*D*A.wt k ℓ := by
  have hx := A.Xpos k ℓ
  have hn := A.positive
  have hs := samplingConstant_nonneg
  have hh := A.Hpos ℓ
  have he := A.levels.nonneg k ℓ
  have hb := bandConstant_pos
  have hg := gridLoss_nonneg
  calc
    _ ≤ dyad k^4*(8192*bandConstant*((R/A.N^14*A.E k ℓ)*(samplingConstant*A.H ℓ*D))*
        (1+X A.t.n k ℓ)) := by gcongr
    _ = gridLoss*R/A.N^14*D*(dyad k^4*A.H ℓ)*(1+X A.t.n k ℓ)*A.E k ℓ := by
        unfold gridLoss
        ring
    _ ≤ gridLoss*R/A.N^14*D*(A.N^4*(1+X A.t.n k ℓ)^4)*(1+X A.t.n k ℓ)*A.E k ℓ := by
        gcongr _ * ?_ * _ * _
        exact A.mass_four _ _
    _ = gridLoss*R/A.N^10*D*((1+X A.t.n k ℓ)^5*A.E k ℓ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (A.wt_power (by decide : 5 ≤ 6) _ _) (by positivity)

theorem diagonal_cost (hu : Bound partition u D) (k : ℕ) (y : ℝ) (ℓ : ℕ) (τ : Bool) :
    charge k y (probe partition
      ((P A.W A.v ℓ τ * (1 - cutoff (levelCut A.t.n) ℓ)) * u) k y) ≤
      multConstant bandConstant * A.C/A.N^10 * D * A.wt k ℓ := by
  have hm := multConstant_nonneg bandConstant_pos.le
  have hd := hu.nonneg
  have hc := A.nonneg
  have he := A.levels.nonneg k ℓ
  have h := A.levels.diagonal k ℓ τ
  apply (charge_le.mpr (hu.mul_part partition_bands h.nonneg h y)).trans
  change multConstant bandConstant*(A.C/A.N^100*A.E k ℓ)*D ≤ _
  rw [show multConstant bandConstant * A.C / A.N^10 * D * A.wt k ℓ =
    multConstant bandConstant * (A.C/A.N^10 * A.wt k ℓ) * D by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (A.small_power (by decide)) (A.wt_ge _ _) he (by positivity)) hm) hd

theorem model_cost (hu : Bound partition u D) (k : ℕ) (y : ℝ) (ℓ : ℕ) (τ : Bool) :
    charge k y (probe partition (P A.W A.v ℓ τ*u) k y -
      probe partition (A.synthesis ℓ u (P A.W A.v ℓ τ)) k y) ≤
      (multConstant bandConstant + gridLoss) * A.C/A.N^10*D*A.wt k ℓ := by
  have hd := hu.nonneg
  have hP := A.principal_cont ℓ τ
  have hcut := A.levels.diagonal k ℓ τ
  have hs := A.levels.shifted k ℓ τ
  have hc := (A.synthesis_normal ℓ hu hP).continuous
  have hc' := (A.synthesis_normal ℓ hu hs.smooth.continuous).continuous
  erw [←probe_sub partition_bands (hP.mul hu.cont) hc,A.sampling_split ℓ hu,
    probe_sub partition_bands (hcut.smooth.continuous.mul hu.cont) hc']
  have ha := (charge_grid (A.synthesis_bound (ℓ:=ℓ) hu hs y)).trans
    (A.linear_grid_cost A.nonneg hd
      (mul_le_mul_of_nonneg_right (A.small_power (by decide)) (A.levels.nonneg k ℓ)))
  exact (charge_sub _ _ _ _).trans ((add_le_add (A.diagonal_cost hu k y ℓ τ) ha).trans
    (le_of_eq (by ring)))


theorem linear_level (hu : Bound partition u D) (k : ℕ) (y : ℝ) (ℓ : ℕ) (τ : Bool) :
    charge k y (probe partition (P A.W A.v ℓ τ*u) k y -
      group A.t (observe partition k y (A.linearTerms u)) ℓ τ) ≤
      linearLoss * A.C/A.N^10*D*A.wt k ℓ := by
  have hc := A.nonneg
  have hb := A.discrepancy_bound (k:=k) (ℓ:=ℓ) hu τ y
  have he := (charge_grid hb).trans (A.linear_grid_cost
    (mul_nonneg (by norm_num) hc) hu.nonneg le_rfl)
  let b := probe partition (A.synthesis ℓ u (P A.W A.v ℓ τ)) k y
  let q := group A.t (observe partition k y (A.linearTerms u)) ℓ τ
  rw [show probe partition (P A.W A.v ℓ τ*u) k y - q =
      (probe partition (P A.W A.v ℓ τ*u) k y - b) - (q-b) by abel]
  exact (charge_sub _ _ _ _).trans ((add_le_add (A.model_cost hu k y ℓ τ) he).trans
    (le_of_eq (by unfold linearLoss;ring)))

theorem linear_exterior (u : Profile) (k : ℕ) (y : ℝ) :
    Lattice.exterior A.t (observe partition k y (A.linearTerms u)) = 0 := by
  apply Lattice.exterior_zero
  intro g m hm
  have he : A.linearTerms u (g,m) = 0 := by
    funext ξ
    change A.system.weight ξ (g,m) * A.scheme.lift u g m = 0
    rw [A.outside_zero _ _ hm,mul_zero]
  simp [observe,he,probe,part,inverse]

/-- The full linear operator differs from the identity by O(N⁻¹⁰)
on the real-line space. -/
theorem linear_bound (hu : Bound partition u D) :
    Bound partition (u - A.system.linear u) (linearConstant A.C/A.N^10*D) := by
  have hc := A.nonneg
  have hd := hu.nonneg
  have hl := linearLoss_nonneg
  have hg := linearConstant_nonneg A.C
  have hF : Normal (A.linearTerms u) := System.normal_linear A.cont hu
  have hL : Continuous (A.system.linear u) := hF.continuous
  apply charge_normal (by positivity) (hu.cont.sub hL)
  intro k y
  erw [probe_sub partition_bands hu.cont hL]
  have hp : HasSum (observe partition k y (A.linearTerms u))
      (probe partition (A.system.linear u) k y) :=
    hF.probe_sum partition_bands k y
  have hs := Lattice.split A.t hp
  rw [A.linear_exterior,sub_zero] at hs
  let F (ℓ : ℕ) (τ : Bool) := probe partition (P A.W A.v ℓ τ*u) k y -
    group A.t (observe partition k y (A.linearTerms u)) ℓ τ
  have hh : HasSum (fun ℓ => ∑ τ : Bool, F ℓ τ)
      (probe partition u k y - probe partition (A.system.linear u) k y) := by
    apply ((A.principal_sum hu.cont k y).sub hs).congr_fun
    intro ℓ
    simp only [F,Finset.sum_sub_distrib]
  exact (A.level_sum (D:=linearLoss*A.C/A.N^10*D) (by positivity) hh (A.linear_level hu k y)).trans
    (le_of_eq (by unfold linearConstant;ring))

end Layout

#print axioms Layout.linear_bound
end
end SectionNine
