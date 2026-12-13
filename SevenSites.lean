import SevenAnchor
import OffAnchorCost

/-!
# Last-class estimates on the chosen hierarchy

The anchor and the remaining representatives are bounded separately.
The common constant depends on the displacement bound D. All estimates
are uniform in the frequency, level, site and trial displacements.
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
open SectionFive.Scale (offFactor offFactor_pos off_cost)

def siteConstant (D : ℝ) := anchorFactor D + dominantFactor + offFactor

theorem siteConstant_pos (hD : 0 ≤ D) : 0 < siteConstant D :=
  add_pos (add_pos (anchorFactor_pos hD) dominantFactor_positive) offFactor_pos

/-- The concrete solution of the prescription problem supplies every
last-class symbol estimate required by the continuous operator. -/
theorem site_estimates (h : S.DensityInputs J δ) (hs : S.Balanced s)
    (hD : 0 ≤ D) (hδ : Small S D δ) :
    SiteBounds (S.tree s) (S.eta s J δ) J S.U S.N S.W S.v S.E (siteConstant D) := by
  have ha := anchorFactor_pos hD
  have hb := dominantFactor_positive
  have ho := offFactor_pos
  have hp := S.real_pos
  have h1 : anchorFactor D + dominantFactor ≤ siteConstant D :=
    le_add_of_nonneg_right ho.le
  have h2 : anchorFactor D ≤ siteConstant D := (le_add_of_nonneg_right hb.le).trans h1
  have h3 : offFactor ≤ siteConstant D := le_add_of_nonneg_left (add_nonneg ha.le hb.le)
  constructor
  · intro k i
    exact (anchor_bound S h hs hD hδ k i).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
        (S.E_pos _ _).le)
  · intro k i
    exact (anchor_difference S h hs hD hδ k i).mono
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (by positivity))
        (S.E_pos _ _).le)
  · intro k i
    exact (off_cost h hs k i).mono
      (mul_le_mul_of_nonneg_right
        (div_le_div₀ (siteConstant_pos hD).le h3 (by positivity)
          (pow_le_pow_right₀ S.N_one (by decide))) (S.E_pos _ _).le)

#print axioms site_estimates
end
end SectionSeven
