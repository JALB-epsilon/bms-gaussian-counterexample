import KernelAudit
import Lean.Util.CollectAxioms

/-!
# Dependencies of the numbered results

After building KernelAudit, run `lake env lean lean/docs/TraceTheorem.lean`.
For each root, traverse the checked environment as in `#print axioms`.
Require the listed theorems to occur in the transitive closure of that
root. The closure includes declaration types and proof terms. Section
numbers record the correspondence described in ProofMap.md.
-/

open Lean Elab Command

set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let entries : Array (Name × Array (String × Name)) := #[
    (`AbsoluteMoment.Atomic.theorem1, #[
      ("2.3", `AbsoluteMoment.Atomic.theorem1_of_harmonics),
      ("2.3", `AbsoluteMoment.Atomic.theorem1_of_three_lemmas),
      ("2.3", `AbsoluteMoment.Atomic.Construction.eventual_paperLaw),
      ("2.3", `AbsoluteMoment.Atomic.Construction.estimate_residual),
      ("2.3", `AbsoluteMoment.Atomic.cancel),
      ("2.3", `AbsoluteMoment.Atomic.centralBracket_scale),
      ("2.3", `AbsoluteMoment.Atomic.residueBracket_scale),
      ("2.3", `AbsoluteMoment.Atomic.sideBracket_scale),
      ("2.3", `AbsoluteMoment.Atomic.Decay.bracket),
      ("2.3", `AbsoluteMoment.Atomic.expansion_of_cosets),
      ("2.3", `AbsoluteMoment.Atomic.mass_char),
      ("2.3", `AbsoluteMoment.Atomic.Decay.sum_moments),
      ("2.3", `AbsoluteMoment.Atomic.main_integral_scaled),
      ("2.3", `AbsoluteMoment.Atomic.side_scaled),
      ("2.3", `AbsoluteMoment.Atomic.Construction.sampled_decay),
      ("2.3", `AbsoluteMoment.Atomic.lawPair_of_rows_mass),
      ("3.1", `AbsoluteMoment.Atomic.Central.central_lemma),
      ("3.1", `AbsoluteMoment.Atomic.Central.Layers.cancellation),
      ("3.1", `AbsoluteMoment.Atomic.Central.Controlled.half_decay),
      ("3.1", `AbsoluteMoment.Atomic.Central.cutoffError_controlled),
      ("3.2", `AbsoluteMoment.Atomic.Side.side_lemma),
      ("3.2", `AbsoluteMoment.Atomic.Side.diagQ_lower),
      ("3.2", `AbsoluteMoment.Atomic.Side.fixed_point),
      ("4", `AbsoluteMoment.Atomic.HarmonicConstruction.returns),
      ("4", `AbsoluteMoment.Atomic.harmonic_construction),
      ("4", `AbsoluteMoment.Atomic.band_inputs),
      ("4", `AbsoluteMoment.Atomic.BandInput.harmonics),
      ("4", `SectionTen.returns),
      ("4", `ReturnBridge.PowerData.returns),
      ("4", `BetaBridge.returns_of_raw),
      ("5", `AbsoluteMoment.Atomic.band_inputs_of_concrete),
      ("5", `AtomicMellin.coefficient_pos),
      ("5", `AtomicMellin.padicD_power_law),
      ("5", `AtomicMellin.fourier_logProfile_mellin),
      ("5", `AtomicMellin.mellin_mixture),
      ("5", `SectionFive.Scale.digit_bit),
      ("5", `SectionFive.Scale.digit_unit),
      ("5", `SectionFive.Scale.Level.child_inherits),
      ("5", `SectionFive.Scale.Level.child_leaves),
      ("5", `SectionFive.Scale.Level.child_inj),
      ("6", `RieszDigits.Blocks.layer_partial),
      ("6", `SectionSix.Tree.Realization.at_site),
      ("6", `SectionFive.Scale.DensityInputs.other_re_early),
      ("6", `SectionFive.Scale.DensityInputs.other_re_late),
      ("6", `CyclicModes.Late.restored_increment),
      ("6", `CyclicModes.clip_error),
      ("6", `UnitDensity.Valid.density_lower),
      ("6", `UnitDensity.Valid.probability),
      ("6", `SectionSix.Tree.Realization.displacement_at),
      ("7", `SectionFive.Scale.peak_budget),
      ("7", `SectionFive.Scale.level_budget),
      ("7", `SectionFive.Scale.dominant),
      ("7", `SectionSeven.anchor_difference),
      ("7", `SectionFive.Scale.residual_product_scaled),
      ("7", `SectionFive.Scale.off_cost),
      ("7", `SectionFive.Scale.exceptional_peak),
      ("8", `AbsoluteMoment.Atomic.integer_band_estimates),
      ("8", `SectionEight.level_bound),
      ("8", `SectionEight.level_sum),
      ("8", `SectionEight.total_band_bound),
      ("8", `IntegerBands.normalized_real),
      ("8", `IntegerBands.solve_discrete),
      ("9", `SectionNine.eventually_concrete),
      ("9", `SectionNine.Layout.sampling_split),
      ("9", `SectionNine.Layout.linear_bound),
      ("9", `SectionNine.Layout.origin_bound),
      ("9", `SectionNine.Layout.higher_bound),
      ("9", `SectionNine.System.Estimates.outputs),
      ("9", `ContinuousMellin.weighted_power_law_near_zero),
      ("9", `ContinuousMellin.weighted_power_law),
      ("10", `CylinderFourier.resolved_bound),
      ("10", `CylinderFourier.resolved_fourier),
      ("10", `SectionTen.SamplesOn.raw),
      ("10", `SectionTen.Data.raw)]),
    (`AbsoluteMoment.Atomic.corollary1, #[
      ("2.1", `AbsoluteMoment.Atomic.theorem1),
      ("2.1", `AbsoluteMoment.Atomic.Theorem1.original_walk)]),
    (`AbsoluteMoment.Atomic.corollary2, #[
      ("2.1", `AbsoluteMoment.Atomic.theorem1),
      ("2.1", `AbsoluteMoment.Atomic.PaperLaw.strict_charFun),
      ("2.1", `AbsoluteMoment.Atomic.PaperLaw.limsup_charFun)])]
  for (root, required) in entries do
    unless env.checked.get.find? root matches some (.thmInfo _) do
      throwError "{root} is not a theorem"
    let (_, state) := ((CollectAxioms.collect root).run env).run {}
    for ax in state.axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} for {root}"
    logInfo m!"{root} ({required.size} dependencies checked)"
    for (sectionNo, name) in required do
      unless state.visited.contains name do
        throwError "{name} from section {sectionNo} is missing from the dependencies of {root}"
      unless env.checked.get.find? name matches some (.thmInfo _) do
        throwError "{name} is not a theorem"
      let some idx := env.getModuleIdxFor? name | throwError "Missing module for {name}"
      logInfo m!"  {sectionNo}  {name}  {env.allImportedModuleNames[idx.toNat]!}.lean"
