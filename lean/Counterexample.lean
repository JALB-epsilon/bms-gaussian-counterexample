import CircleEvidence

/-!
# A non-Gaussian walk with Gaussian mean absolute displacement

CircleEvidence proves existence of the harmonic data. The reduction in
Reductions applies the three interval lemmas to construct the step law.
PlainStatement restates both normalizations using mathlib alone in the
theorem statements.
-/

noncomputable section
namespace AbsoluteMoment.Atomic

/-- Theorem 1.1. The construction works for every sufficiently large j.
The law may depend on j. It is fixed before n varies. -/
theorem theorem11 : Theorem11 :=
  theorem11_of_harmonics harmonic_construction

/-- The characterization problem in the units E|Sₙ| = √n. -/
theorem non_gaussian_walk : ∃ μ, Counterexample μ :=
  theorem11.original

#print axioms theorem11
#print axioms non_gaussian_walk
end AbsoluteMoment.Atomic
