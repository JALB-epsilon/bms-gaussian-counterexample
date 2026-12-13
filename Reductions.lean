import Assembly11
import SideLemma
import CentralConclusion
import SectionTen

/-!
# Theorem 1.1 from the harmonic construction

Lemmas 2.2 and 2.3 hold by the central and side proofs. Section 10
and Section 4 reduce Lemma 2.1 to data on the 5-adic units. The existence
assertion below is proved in CircleEvidence using Sections 5–9.
The parameter j can depend on the desired number of matching moments.
The law, once chosen, is independent of the number of summands.
-/

noncomputable section
namespace AbsoluteMoment.Atomic

open Construction MeasureTheory Filter ReturnBridge PoissonLaw
open AtomicMellin (Units₅ padicZ)
open ContinuousMellin (Samples)
open scoped AtomicMellin Real Topology

/-- Sections 5–9. The conditions refer to one measure, one grid and
one family of displacements, chosen before the scale σ. -/
def HarmonicConstruction (j : ℕ) : Prop :=
  ∃ (ι : Type) (G : SectionTen.Grid ι) (η : Measure Units₅)
    (lam K U lo hi r : ℝ) (B : ℝ → ℝ) (D : ℂ → Samples) (W : ι → ℝ),
    IsProbabilityMeasure η ∧
    PowerData η (order j) lam K U B D ∧ 0 < lam ∧
    (∃ m, (padicZ η (order j) m).im ≠ 0) ∧
    CylinderBounds η lo hi ∧ SectionTen.SamplesOn G (order j) D r W

theorem HarmonicConstruction.returns {j : ℕ} (h : HarmonicConstruction j) : ReturnsLemma j := by
  obtain ⟨ι, G, η, lam, K, U, lo, hi, r, B, D, W, hη, hp, hl, hn, hc, hs⟩ := h
  exact SectionTen.returns hp hl hn hc hs

/-- Main implication. The input must hold for all sufficiently large j.
In particular its witnesses must work for the full sequence of harmonics. -/
theorem theorem11_of_harmonics
    (hH : ∀ᶠ j : ℕ in atTop, HarmonicConstruction j) : Theorem11 := by
  exact theorem11_of_three_lemmas (hH.mono fun _ h => h.returns)
    ((eventually_ge_atTop (1:ℕ)).mono fun _ hj => Central.central_lemma hj)
    (Eventually.of_forall fun j => Side.side_lemma (smooth j))

/-- Select a single law after prescribing the finite moment order d.
The same law has all positive-integer readings and an atom at the origin.
The bound d may be zero. -/
theorem Theorem11.finite_moments (h : Theorem11) (d : ℕ) :
    ∃ (j : ℕ) (σ : ℝ) (μ : ProbabilityMeasure ℝ), 1 < σ ∧ PaperLaw j σ μ ∧
      0 < (μ : Measure ℝ) {0} ∧ ∀ k : ℕ, k ≤ d → MomentMatches μ k := by
  obtain ⟨j₀,hj⟩ := h
  obtain ⟨σ,hσ,μ,hμ⟩ := hj (j₀+d) (by omega)
  exact ⟨_,σ,μ,hσ,hμ,hμ.atom_zero hσ, fun k hk => hμ.moments k (by omega)⟩

/-- Return to the normalization E|Sₙ| = √n. The conclusion includes a
proof that the rescaled law differs from every Gaussian law. -/
theorem counterexample_of_harmonics
    (hH : ∀ᶠ j : ℕ in atTop, HarmonicConstruction j) :
    ∃ P : ProbabilityMeasure ℝ, Counterexample P :=
  (theorem11_of_harmonics hH).original

#print axioms theorem11_of_harmonics
#print axioms Theorem11.finite_moments
#print axioms counterexample_of_harmonics

end AbsoluteMoment.Atomic
