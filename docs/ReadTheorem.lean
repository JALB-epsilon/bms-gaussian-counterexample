import KernelAudit

/-!
# A short inspection script

First read the target, then the hypothesis, then the implication.
An implication can be kernel-checked even when no witness of its
hypothesis has been constructed.
-/

open AbsoluteMoment.Atomic

#print Theorem11
#print PaperLaw
#print MomentMatches
#print AbsoluteMoment.Prefix.absSumMoment
#print Counterexample

#print HarmonicConstruction
#print ReturnBridge.PowerData
#print PoissonLaw.CylinderBounds
#print SectionTen.Grid
#print SectionTen.SamplesOn

#print BandInput
#print LineBounds
#print SectionNine.System.Estimates
#check IntegerBands.solve_discrete
#check SectionNine.System.Estimates.outputs
#check BandInput.harmonics
#check theorem11_of_band_estimates
#print axioms theorem11_of_band_estimates

#print Construction.CentralLemma
#print Construction.CentralEstimates
#print Construction.SideLemma
#print Construction.SideEstimates
#print Construction.ReturnsLemma
#print Construction.ReturnEstimates
#check Central.central_lemma
#check Side.side_lemma
#check HarmonicConstruction.returns
#check theorem11_of_three_lemmas
#check theorem11_of_harmonics
#check Theorem11.finite_moments
#check counterexample_of_harmonics
#print axioms Central.central_lemma
#print axioms Side.side_lemma
#print axioms HarmonicConstruction.returns
#print axioms IntegerBands.solve_discrete
#print axioms SectionNine.System.Estimates.outputs
#print axioms BandInput.harmonics
#print axioms theorem11_of_three_lemmas
#print axioms theorem11_of_harmonics
#print axioms Theorem11.finite_moments
#print axioms counterexample_of_harmonics
