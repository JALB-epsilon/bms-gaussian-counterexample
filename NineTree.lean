import NineCutoffs
import NineCorrection
import SiteFamily

/-!
# Sampling the explicit hierarchy

Each signed anchor gives a disjoint inner class at depth D+2. Every
site is assigned its last outer class when one exists. The explicit
sampling scheme uses the same indexing as both of these partitions.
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

open SectionFive (Scale)
open SectionSix (Tree)

def hierarchy (S : Scale) (s : S.Signs) (a : ℕ → ℝ) : Scheme :=
  schemeOfGrid S.n S.n_pos (S.tree s).grid (fun _ => rfl) a

/-- This sample estimate includes summability over the grid, with
no extra hypotheses on the cutoffs or on the tree. -/
theorem hierarchy_samples (S : Scale) (s : S.Signs) (a : ℕ → ℝ)
    {J : ℝ} (hJ : (S.N:ℝ)^200 ≤ J) :
    SampleBounds (hierarchy S s a) partition J
      (sampleConstant bandConstant bandConstant) (sampleMass S.n) := by
  apply grid_samples
  have he : sampleMass S.n = S.sampleMass := by
    funext ℓ
    cases ℓ <;> rfl
  rw [he]
  exact S.tree_summable s hJ

variable (T : Tree)

open Classical in
def owner (m : Site) : Option (Node T.n) :=
  if h : ∃ i : Node T.n, T.Last i.1 i.2 m then some (Classical.choose h) else none

theorem owner_some (i : Node T.n) (m : Site) :
    owner T m = some i ↔ T.Last i.1 i.2 m := by
  unfold owner
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact Classical.choose_spec h
    · intro hi
      exact T.last_unique (Classical.choose_spec h) hi
  · exact ⟨by simp,fun hi => (h ⟨i,hi⟩).elim⟩

theorem owner_none (m : Site) :
    owner T m = none ↔ ∀ ℓ i, ¬ T.outer ℓ i m := by
  constructor
  · intro h
    rcases T.classify m with h' | ⟨ℓ,i,hi⟩
    · exact h'
    · have hh := (owner_some T ⟨ℓ,i⟩ m).2 hi
      simp [h] at hh
  · intro h
    unfold owner
    rw [dif_neg]
    exact fun ⟨i,hi⟩ => h i.1 i.2 hi.1

theorem owner_inner {i : Node T.n} {m : Site} (h : T.grid.hits i m) :
    owner T m = some i :=
  (owner_some T i m).2 (T.inner_last h)

#print axioms hierarchy_samples
#print axioms owner_inner
end
end SectionNine
