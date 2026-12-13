import SevenSites
import ExteriorEstimate
import NineLine

/-!
# Continuous correction on the prescribed probability measure

Every trial displacement satisfying the Section 8 bound gives a
probability law on the units. Its explicit Section 7 estimates imply
the real-line contraction for all sufficiently large grid sizes.
The threshold is uniform over the trial displacements and the order J.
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
open AbsoluteMoment.Atomic (LineBounds)
open SectionFive.Scale (dominantFactor)
open SectionSeven (siteConstant site_estimates exteriorFactor exteriorFactor_pos
  exterior_estimate)
open SectionEight (Small)

variable {S : Scale} {s : S.Signs} {J D : ℝ} {δ : S.Shift}

/-- There are no symbol estimates left to assume at this interface.
The displacement bound is quantitative and uses only the grid sizes. -/
theorem concrete (h : S.DensityInputs J δ) (hs : S.Balanced s)
    (hD : 0 ≤ D) (hδ : Small S D δ)
    (hn : Large (max dominantFactor (siteConstant D)) exteriorFactor S.N) :
    LineBounds J S.U (envelope S.W S.v) (S.eta s J δ) :=
  lineBounds S s (h.probability hs) h.high (S.dominant h.schedule)
    (site_estimates S h hs hD hδ) exteriorFactor_pos.le (exterior_estimate h hs) hn

/-- Uniform real-line input for the joint integer and real construction. -/
theorem eventually_concrete (D : ℝ) (hD : 0 ≤ D) :
    ∃ N₀ : ℕ, ∀ (S : Scale), N₀ ≤ S.N →
      ∀ {s : S.Signs} {J : ℝ} {δ : S.Shift},
      S.DensityInputs J δ → S.Balanced s → Small S D δ →
      LineBounds J S.U (envelope S.W S.v) (S.eta s J δ) := by
  obtain ⟨N₀,hN⟩ := eventually_large (max dominantFactor (siteConstant D)) exteriorFactor
  exact ⟨N₀,fun S hn _ _ _ h hs hδ => concrete h hs hD hδ (hN S.N hn)⟩

#print axioms concrete
#print axioms eventually_concrete
end
end SectionNine
