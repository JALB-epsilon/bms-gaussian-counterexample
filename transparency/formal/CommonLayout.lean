import CircleEvidence
import IntegerError

/-!
# Lemmas 8.1, 9.1 and 9.2 on one family of sites

The integer output and the continuous linear and nonlinear estimates
share a unit law, an envelope and a sampling scheme. The construction
chooses the scale threshold before the displacements and the disk variable.
-/

open AbsoluteMoment.Atomic SectionFive SectionSeven SectionEight SectionNine IntegerBands
open SectionFive.Scale (dominantFactor)
noncomputable section
namespace HarmonicBounds
def M := max dominantFactor (siteConstant deltaConstant)

theorem same_layout :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N →
      ∀ s : S.Signs, S.Balanced s → ∀ J : ℝ, (S.N:ℝ)^200 ≤ J →
      ∀ u ∈ admissible partition (1/(S.N:ℝ)^20),
      let η := S.eta s J (displacement S u)
      let F := normalized J S.U (envelope S.W S.v) η
      RealSequence F ∧
      BandBound partition (C * (1/(S.N:ℝ)^100 + (S.N:ℝ)^10 * (1/(S.N:ℝ)^20)^2)) (F - u) ∧
      ∃ A : Layout, A.η = η ∧ A.J = J ∧ A.N = (S.N:ℝ) ∧ A.U = S.U ∧
        A.B = envelope S.W S.v ∧ A.scheme = sampling (S.tree s) S.v ∧
        (∀ {f D}, Bound partition f D →
          Bound partition (f - A.system.linear f) (linearConstant M/(S.N:ℝ)^10*D)) ∧
        (∀ z : ℂ, ‖z‖ ≤ 1/4 →
          Bound partition (A.system.equation z 0)
            (initialConstant M exteriorFactor*(S.N:ℝ)^10*‖z‖^2) ∧
          ∀ {f g D}, Bound partition f (1/(S.N:ℝ)^20) →
            Bound partition g (1/(S.N:ℝ)^20) → Bound partition (f-g) D →
            Bound partition (A.system.residual z f g)
              (higherConstant M*(S.N:ℝ)^10*
               (1/(S.N:ℝ)^20+1/(S.N:ℝ)^20+‖z‖^2)*D)) := by
  obtain ⟨C,hC,Nc,hc⟩ := IntegerError.lemma8_1
  obtain ⟨Nd,hd⟩ := exists_nat_ge deltaConstant
  obtain ⟨Nr,hr⟩ := Scale.eventually_ready
  obtain ⟨Nv,hv⟩ := Scale.eventually_largeDensity
  obtain ⟨Nl,hl⟩ := SectionNine.eventually_large M exteriorFactor
  refine ⟨C, hC, Nc+Nd+Nr+Nv+Nl, ?_⟩
  intro S hS s hs J hJ u hu η F
  have hN : deltaConstant ≤ S.N := hd.trans (Nat.cast_le.mpr (by omega))
  have hδ := displacement_small S hu
  have h : S.DensityInputs J (displacement S u) :=
    ⟨hr S (by omega),hv S (by omega),hJ,admissible_of_small deltaConstant_pos.le hN hδ⟩
  have hL := S.dominant h.schedule
  have hB := site_estimates S h hs deltaConstant_pos.le hδ
  let A : Layout := ⟨S,s,η,h.probability hs,J,hJ,S.U,S.W,S.v,S.E,M,
    hL.enlarge (Nat.cast_nonneg _) (le_max_left _ _),
    hB.enlarge (Nat.cast_nonneg _) hL.nonneg (le_max_right _ _)⟩
  have h8 := hc S (by omega) s hs J hJ u hu
  refine ⟨h8.1,h8.2,A,rfl,rfl,rfl,rfl,rfl,rfl,fun hf => A.linear_bound hf,?_⟩
  intro z hz
  exact ⟨A.origin_bound exteriorFactor_pos.le (exterior_estimate h hs) hz,
    fun hf hg hfg => A.higher_bound (hl S.N (by omega)).1 hz hf hg hfg⟩

#print axioms HarmonicBounds.same_layout
end HarmonicBounds
