import DiscreteEquation
import SiteRealization
import NineCorrection
import Reductions

/-!
# From the band estimates to the probability law

The integer variables range over the compact set from Section 8. At a
trial sequence u we prescribe the displacements, then build a positive
measure on the units by its layers. Only an error bound is requested
for the normalized discrete map. The fixed-point argument supplies the
exact equations. For the same measure the analytic contraction in Section 9
produces a single family of corrections on the line.

This separates the concrete estimates still required from existence of
solutions to the two infinite systems. No exact harmonic cancellation is
assumed in `BandInput`.
-/

noncomputable section
namespace AbsoluteMoment.Atomic

open Filter MeasureTheory IntegerBands SectionNine
open Construction (order order_pos)
open UnitDensity (Layer law)
open AtomicMellin (Units₅ Sites padicZ)
open scoped AtomicMellin

/-- The real-frequency estimates may be proved separately after the
unit measure is fixed. They use that same measure, exponent and envelope. -/
def LineBounds (J U : ℝ) (B : ℝ → ℝ) (η : Measure Units₅) : Prop :=
  ∃ (S : SectionNine.System) (r R P : ℝ), S.η = η ∧ S.J = J ∧
    S.U = U ∧ S.B = B ∧ S.Estimates r R P

/-- Quantitative input. The data can depend on the moment index j.
For a fixed j the bounds cover every trial sequence in one compact set. -/
structure BandInput (j : ℕ) where
  tree : SectionSix.Tree
  ψ : Family
  C : ℝ
  R : ℝ
  U : ℝ
  B : ℝ → ℝ
  h : Seq → tree.Target
  f : Seq → ℕ → Layer
  bands : Bands ψ C
  radius : 0 < R
  even : ∀ x, B (-x) = B x
  pos : ∀ x, 0 < B x
  realizes : ∀ u ∈ admissible ψ R, tree.Realization (order j) (h u) (f u)
  nonreal : ∀ u ∈ admissible ψ R, ∃ ℓ r, (h u ℓ r).im ≠ 0
  continuous : ∀ m k,
    ContinuousOn (fun u => UnitHaar.increment (order j) m (f u k)) (admissible ψ R)
  error : ∀ u ∈ admissible ψ R,
    BandBound ψ (3*R/4) (normalized (order j) U B (law (f u)) - u)
  line : ∀ u ∈ admissible ψ R, LineBounds (order j) U B (law (f u))

/-- The discrete and continuous solvers use compatible data. No choice
of a new law is made during the correction across an interval. -/
theorem BandInput.harmonics {j : ℕ} (A : BandInput j) : HarmonicConstruction j := by
  have hc : ∀ m, ContinuousOn (fun u => padicZ (law (A.f u)) (order j) m)
      (admissible A.ψ A.R) := by
    intro m
    rw [continuousOn_iff_continuous_restrict]
    exact SectionSix.Tree.continuity
      (T := A.tree) (H := fun u : admissible A.ψ A.R => A.h u)
      (F := fun u : admissible A.ψ A.R => A.f u)
      (fun u => A.realizes _ u.property) (order_pos j)
      (fun m k => (A.continuous m k).restrict) m
  obtain ⟨u,hu,hl,h0,hk⟩ := solve_discrete A.bands A.radius (order_pos j)
    A.even A.pos (U := A.U) (η := fun u => law (A.f u))
    (fun x hx => (A.realizes _ hx).valid.probability) hc A.error
  obtain ⟨S,r,R,P,hη,hJ,_,_,hS⟩ := A.line u hu
  have hm := A.realizes u hu
  obtain ⟨ℓ,i,hi⟩ := A.nonreal u hu
  have hn := hm.nonreal ℓ i hi
  obtain ⟨hi',hb⟩ := hm.valid.cylinders
  rw [← hη, ← hJ] at h0 hk hn
  rw [← hη] at hb
  obtain ⟨D,hd,hs⟩ := hS.outputs _ h0 hk
  refine ⟨_, S.scheme.grid, S.η, A.R * A.B 0 / 4, S.L * (2 * P),
    S.U, (1/4)*(5/4), hi', r, S.B, D, (fun i => S.L * (2*P) * S.H i.1), S.prob, ?_, hl, ?_, hb, ?_⟩
  · rw [← hJ]
    exact hd
  · rw [← hJ]
    exact ⟨_,hn⟩
  · rw [← hJ]
    exact hs

/-- An alternative entry point with only a band error, sample estimates
and the line contraction instead of the exact harmonic equations. -/
theorem theorem11_of_band_estimates
    (h : ∀ᶠ j : ℕ in atTop, Nonempty (BandInput j)) : Theorem11 :=
  theorem11_of_harmonics (h.mono fun _ a => a.elim fun A => A.harmonics)

#print axioms BandInput.harmonics
#print axioms theorem11_of_band_estimates

end AbsoluteMoment.Atomic
