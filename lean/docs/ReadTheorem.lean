import KernelAudit

/-!
# Inspect the counterexample

Read the public probability statements first. The next block shows
the proof of the harmonic existence theorem, the data it provides,
and the intermediate reductions. All assertions are queries.
-/

open AbsoluteMoment.Atomic

-- Theorem 1 and Corollaries 1 and 2 in the order of the paper
#check theorem1
#print axioms theorem1
#check corollary1
#print axioms corollary1
#check corollary2
#print axioms corollary2
#check PaperLaw.limsup_charFun
#print axioms PaperLaw.limsup_charFun

-- Expanded statements and simultaneous normalizations
#check gaussian_displacement_counterexample
#check any_finite_moments
#print axioms gaussian_displacement_counterexample
#print axioms any_finite_moments
#check Walk.simultaneous
#check Walk.original_units
#print axioms Walk.simultaneous
#print axioms Walk.original_units

-- Comparisons against propositions compiled with mathlib alone
#print MathlibWalkAudit.check_statement
#print MathlibWalkAudit.check_order
#print MathlibWalkAudit.check_original
#print MathlibWalkAudit.check_sharpness
#print axioms MathlibWalkAudit.check_statement
#print axioms MathlibWalkAudit.check_order
#print axioms MathlibWalkAudit.check_original
#print axioms MathlibWalkAudit.check_sharpness
#check MathlibWalkAudit.check_theorem1_iff
#print axioms MathlibWalkAudit.check_theorem1_iff

-- The paper's statement, its proof and the construction
#print theorem1
#check non_gaussian_walk
#print axioms non_gaussian_walk
#print Theorem1
#print PaperLaw
#print MomentMatches
#print AbsoluteMoment.Prefix.absSumMoment
#print Counterexample
#print band_inputs
#print harmonic_construction
#check returns_lemma
#print axioms band_inputs
#print axioms harmonic_construction
#print axioms returns_lemma

-- Inputs supplied by the construction
#check SectionSeven.regroup
#check SectionEight.level_bound
#check integer_band_estimates
#check SectionNine.eventually_concrete
#print axioms integer_band_estimates
#print axioms SectionNine.eventually_concrete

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
#check theorem1_of_band_estimates
#print axioms theorem1_of_band_estimates

#print Construction.CentralLemma
#print Construction.CentralEstimates
#print Construction.SideLemma
#print Construction.SideEstimates
#print Construction.ReturnsLemma
#print Construction.ReturnEstimates
#check Central.central_lemma
#check Side.side_lemma
#check HarmonicConstruction.returns
#check theorem1_of_three_lemmas
#check theorem1_of_harmonics
#check Theorem1.finite_moments
#check counterexample_of_harmonics
#print axioms Central.central_lemma
#print axioms Side.side_lemma
#print axioms HarmonicConstruction.returns
#print axioms IntegerBands.solve_discrete
#print axioms SectionNine.System.Estimates.outputs
#print axioms BandInput.harmonics
#print axioms theorem1_of_three_lemmas
#print axioms theorem1_of_harmonics
#print axioms Theorem1.finite_moments
#print axioms counterexample_of_harmonics
