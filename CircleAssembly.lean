import ConcreteAssembly
import CircleLevel

/-!
# The uniform integer error

The trial displacement, the exact integer sum and all the estimates
below refer to one choice of grid and positive measure. The estimate
holds on the entire ball used in the compact fixed-point argument.
-/

noncomputable section
namespace AbsoluteMoment.Atomic

open IntegerBands SectionNine
open SectionFive (Scale)
open SectionSeven (envelope)
open SectionEight

theorem integer_band_estimates :
    ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N →
      ∀ {s : S.Signs} {J : ℝ} {u : Seq},
        u ∈ admissible partition (1/(S.N:ℝ)^20) → S.DensityInputs J (displacement S u) →
        S.Balanced s → Small S deltaConstant (displacement S u) →
        BandBound partition (3*(1/(S.N:ℝ)^20)/4)
          (normalized J S.U (envelope S.W S.v) (S.eta s J (displacement S u)) - u) := by
  obtain ⟨N₀,hN⟩ := total_band_bound (2*signConstant)
    (mul_nonneg (by norm_num) signConstant_pos.le)
  refine ⟨N₀,?_⟩
  intro S hS s J u hu h hs hδ
  exact hN S hS (exactLevel S s J (displacement S u)) h hs
    (level_bound S hu h hs hδ) (level_sum S h hs)

#print axioms integer_band_estimates
end AbsoluteMoment.Atomic
