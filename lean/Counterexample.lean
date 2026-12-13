import CircleEvidence

/-!
# Theorem 1. An atomic law with the Gaussian first absolute moments of sums

CircleEvidence proves existence of the harmonic data. The reduction in
Reductions applies the three interval lemmas to construct the step law.
PlainStatement restates both normalizations using mathlib alone in the
theorem statements.
-/

noncomputable section
namespace AbsoluteMoment.Atomic

/-- Theorem 1. The construction works for every sufficiently large j.
The law may depend on j. It is fixed before n varies. -/
theorem theorem1 : Theorem1 :=
  theorem1_of_harmonics harmonic_construction

/-- The characterization problem in the units E|Sₙ| = √n. -/
theorem non_gaussian_walk : ∃ μ, Counterexample μ :=
  theorem1.original

#print axioms theorem1
#print axioms non_gaussian_walk
end AbsoluteMoment.Atomic
