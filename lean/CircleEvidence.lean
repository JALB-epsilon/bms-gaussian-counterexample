import CircleAssembly
import NineConcrete

/-!
# Existence of the harmonic construction

For large j, the interval estimates and both fixed-point arguments use
one system of signed grids. The integer estimate holds on the whole trial
ball. The real-frequency estimate applies at the resulting fixed point.
-/
noncomputable section
namespace AbsoluteMoment.Atomic

open Filter SectionEight

/-- All data required by the two fixed-point arguments exist. -/
theorem band_inputs : ∀ᶠ j : ℕ in atTop, Nonempty (BandInput j) :=
  band_inputs_of_concrete displacement deltaConstant deltaConstant_pos.le
    displacement_cont ⟨0,fun S _ _ hu => displacement_small S hu⟩
    integer_band_estimates (SectionNine.eventually_concrete deltaConstant deltaConstant_pos.le)

/-- The existence statement used in theorem11_of_harmonics. -/
theorem harmonic_construction : ∀ᶠ j : ℕ in atTop, HarmonicConstruction j :=
  band_inputs.mono fun _ a => a.elim fun A => A.harmonics

/-- Lemma 2.1 for every sufficiently large index. -/
theorem returns_lemma : ∀ᶠ j : ℕ in atTop, Construction.ReturnsLemma j :=
  harmonic_construction.mono fun _ h => h.returns

#print axioms band_inputs
#print axioms harmonic_construction
#print axioms returns_lemma
end AbsoluteMoment.Atomic
