import NineExterior

/-!
# The continuous correction from Section 7 estimates

The integer equation and the continuous equation use the same grid
and probability measure. Their common symbol estimates imply both
contraction bounds. The result is an analytic branch of solutions
and the data for the coefficient construction in Section 10.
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

def initialConstant (C C₀ : ℝ) := 2*cellLoss*C^2*initialLoss + outsideConstant C₀

theorem initialConstant_nonneg (C : ℝ) {C₀ : ℝ} (h : 0 ≤ C₀) :
    0 ≤ initialConstant C C₀ := by
  have := cellLoss_nonneg
  have := initialLoss_nonneg
  have := outsideConstant_nonneg h
  unfold initialConstant
  positivity

def budget (C C₀ : ℝ) := initialConstant C C₀ + linearConstant C + higherConstant C

/-- Both thresholds depend only on the uniform symbol constants. -/
def Large (C C₀ N : ℝ) := 32*samplingConstant ≤ N ∧ 12*budget C C₀ ≤ N^2

theorem eventually_large (C C₀ : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Large C C₀ n := by
  obtain ⟨n₀,hn⟩ := exists_nat_gt (max (32*samplingConstant) (max 1 (12*budget C C₀)))
  refine ⟨n₀,fun n h => ?_⟩
  have hu := hn.le.trans (Nat.cast_le.mpr h)
  rcases max_le_iff.mp hu with ⟨hs,ht⟩
  rcases max_le_iff.mp ht with ⟨h1,hb⟩
  exact ⟨hs,hb.trans (le_self_pow₀ h1 (by decide))⟩

namespace Layout

variable (A : Layout) {C₀ : ℝ}

theorem origin_bound (hC : 0 ≤ C₀) (he : Exterior A.t A.η A.J A.U A.N A.B C₀)
    {z : ℂ} (hz : ‖z‖ ≤ 1/4) : Bound partition (A.system.equation z 0)
      (initialConstant A.C C₀*A.N^10 * ‖z‖^2) := by
  have hc := A.nonneg
  have hn := A.positive
  have hl := cellLoss_nonneg
  have hi := initialLoss_nonneg
  have ho := outsideConstant_nonneg hC
  rw [←System.total_equation (S:=A.system) A.cont (Bound.zero _ (le_refl 0)) hz]
  apply (A.grid_bound (A.initial_normal hz)
    (D:=cellLoss*A.C*A.N^5*initialLoss*‖z‖^2) (by positivity)
    (E:=outsideConstant C₀*A.N*‖z‖^2) (by positivity)
    (A.exterior_bound hC he hz) (A.initial_group hz)).mono
  calc
    _ = 2*cellLoss*A.C^2*initialLoss*A.N^5*‖z‖^2 +
        outsideConstant C₀*A.N*‖z‖^2 := by ring
    _ ≤ 2*cellLoss*A.C^2*initialLoss*A.N^10*‖z‖^2 +
        outsideConstant C₀*A.N^10*‖z‖^2 := by
      have h1 : A.N^5 ≤ A.N^10 := pow_le_pow_right₀ A.one (by decide)
      have h2 : A.N ≤ A.N^10 := le_self_pow₀ A.one (by decide)
      gcongr
    _ = _ := by unfold initialConstant;ring

theorem bounds (hC : 0 ≤ C₀) (he : Exterior A.t A.η A.J A.U A.N A.B C₀)
    (hn : 32*samplingConstant ≤ A.N) : A.system.Bounds A.N (budget A.C C₀) := by
  have hi := initialConstant_nonneg A.C hC
  have hl := linearConstant_nonneg A.C
  have hh := higherConstant_nonneg A.C
  have h0 : 0 ≤ budget A.C C₀ := by unfold budget;positivity
  refine ⟨h0,?_,?_,?_⟩
  · intro z hz
    have hu : initialConstant A.C C₀ ≤ budget A.C C₀ := by unfold budget;linarith
    apply (A.origin_bound hC he (hz.trans (System.disk_le_quarter A.two))).mono
    gcongr
  · intro u D hu
    have hd := hu.nonneg
    have hL : linearConstant A.C ≤ 3*budget A.C C₀ := by unfold budget;linarith
    apply (A.linear_bound hu).mono
    gcongr
  · intro z hz u v D hu hv hd
    have hD := hd.nonneg
    have hf := A.factor_nonneg z
    have hH : higherConstant A.C ≤ budget A.C C₀ := by unfold budget;linarith
    apply (A.higher_bound hn (hz.trans (System.disk_le_quarter A.two)) hu hv hd).mono
    change _ ≤ budget A.C C₀*A.N^10*A.factor z*D
    gcongr

/-- Main estimate on the concrete hierarchy. -/
theorem estimates (hC : 0 ≤ C₀) (he : Exterior A.t A.η A.J A.U A.N A.B C₀)
    (hn : Large A.C C₀ A.N) :
    A.system.Estimates (1/A.N^16) A.radius (budget A.C C₀*A.N^10) :=
  (A.bounds hC he hn.1).estimates A.two hn.2

theorem solve (hC : 0 ≤ C₀) (he : Exterior A.t A.η A.J A.U A.N A.B C₀)
    (hn : Large A.C C₀ A.N) :
    ∃ u : ℂ → Profile, A.system.Branch (1/A.N^16) A.radius
      (budget A.C C₀*A.N^10) u :=
  (A.estimates hC he hn).solve

/-- For a measure solving the integer equations, the same displacement
solves the continuous equation and obeys the conductor summability input. -/
theorem outputs (hC : 0 ≤ C₀) (he : Exterior A.t A.η A.J A.U A.N A.B C₀)
    (hn : Large A.C C₀ A.N) (lam : ℝ)
    (h0 : AtomicMellin.F (padicZ A.η A.J) A.J 0 = lam)
    (hf : ∀ k : ℤ, k ≠ 0 → AtomicMellin.F (padicZ A.η A.J) A.J k = 0) :
    ∃ d : ℂ → Samples,
      ReturnBridge.PowerData A.η A.J lam (samplingConstant*(2*(budget A.C C₀*A.N^10)))
        A.U A.B d ∧
      SectionTen.SamplesOn A.t.grid A.J d (1/A.N^16)
        (fun i => samplingConstant*(2*(budget A.C C₀*A.N^10))*A.H i.1) :=
  (A.estimates hC he hn).outputs lam h0 hf

end Layout

#print axioms Layout.estimates
#print axioms Layout.outputs
end
end SectionNine
