import NineConclusion
import BandConstruction

/-!
# The real-line input to the joint construction

The Section 7 hypotheses are stated on the same measure used in the
integer equation. Separate budget constants are allowed for the envelope,
the representatives in each class and the sites outside all classes.
The threshold for N is uniform over all trial measures.
-/

namespace SectionSeven

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open SectionNine
open SectionFive (Scale)
open SectionSix (Tree)
open AtomicMellin (Units₅)
open ContinuousMellin (Site twist)
open scoped AtomicMellin

variable {n : ℕ → ℕ} {N C D : ℝ} {W v : ℕ → ℝ} {E : ℕ → ℕ → ℝ}

theorem Dominant.enlarge (h : Dominant n N W v E C) (hn : 0 ≤ N) (hd : C ≤ D) :
    Dominant n N W v E D := by
  refine ⟨h.positive.trans hd,h.nonneg,h.summable,fun k => (h.budget k).trans hd,
    h.cont,h.even,h.pos,h.sum,?_,?_,?_⟩
  · intro k ℓ τ
    apply (h.principal k ℓ τ).mono
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity))
      (h.nonneg _ _)
  · intro k ℓ τ
    apply (h.diagonal k ℓ τ).mono
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (by positivity))
      (h.nonneg _ _)
  · intro k ℓ τ
    apply (h.shifted k ℓ τ).mono
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (by positivity))
      (h.nonneg _ _)

theorem SiteBounds.enlarge {t : Tree} {η : Measure Units₅} {J U : ℝ}
    (h : SiteBounds t η J U N W v E C) (hn : 0 ≤ N) (he : ∀ k ℓ, 0 ≤ E k ℓ) (hd : C ≤ D) :
    SiteBounds t η J U N W v E D := by
  constructor
  · intro k i
    exact (h.site k i).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (by positivity)) (he _ _))
  · intro k i
    exact (h.difference k i).mono (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hd (by positivity)) (he _ _))
  · intro k i
    exact (h.others k i).mono (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hd (by positivity)) (he _ _))

end
end SectionSeven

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
open AbsoluteMoment.Atomic (LineBounds)

/-- The actual Section 9 estimates discharge the line hypothesis in
BandInput. NineConcrete supplies the Section 7 symbol estimates. -/
theorem lineBounds (S : Scale) (s : S.Signs) {η : Measure Units₅}
    (hp : IsProbabilityMeasure η) {J U : ℝ} (hJ : (S.N:ℝ)^200 ≤ J)
    {W v : ℕ → ℝ} {E : ℕ → ℕ → ℝ} {C C' C₀ : ℝ}
    (hL : Dominant S.n S.N W v E C)
    (hS : SiteBounds (S.tree s) η J U S.N W v E C')
    (hC : 0 ≤ C₀)
    (he : Exterior (S.tree s) η J U S.N (envelope W v) C₀)
    (hn : Large (max C C') C₀ S.N) :
    LineBounds J U (envelope W v) η := by
  let A : Layout :=
    ⟨S,s,η,hp,J,hJ,U,W,v,E,max C C',
      hL.enlarge (Nat.cast_nonneg _) (le_max_left _ _),
      hS.enlarge (Nat.cast_nonneg _) hL.nonneg (le_max_right _ _)⟩
  exact ⟨A.system,_,_,_,rfl,rfl,rfl,rfl,A.estimates hC he hn⟩

/-- A single sufficiently large N works for all measures and all
harmonic indices satisfying the stated uniform symbol estimates. -/
theorem eventually_lineBounds (C C' C₀ : ℝ) (hC : 0 ≤ C₀) :
    ∃ N₀ : ℕ, ∀ (S : Scale), N₀ ≤ S.N → ∀ (s : S.Signs)
      {η : Measure Units₅}, IsProbabilityMeasure η → ∀ {J U : ℝ}, (S.N:ℝ)^200 ≤ J →
      ∀ {W v : ℕ → ℝ} {E : ℕ → ℕ → ℝ},
        Dominant S.n S.N W v E C →
        SiteBounds (S.tree s) η J U S.N W v E C' →
        Exterior (S.tree s) η J U S.N (envelope W v) C₀ →
        LineBounds J U (envelope W v) η := by
  obtain ⟨N₀,hN⟩ := eventually_large (max C C') C₀
  refine ⟨N₀,?_⟩
  intro S hn s η hp J U hJ W v E hL hS he
  exact lineBounds S s hp hJ hL hS hC he (hN _ hn)

#print axioms lineBounds
#print axioms eventually_lineBounds
end
end SectionNine
