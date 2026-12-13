import AtomicAssembly
import UniformCorrection
import AtomicSupport
import Bilateral
import Sampling
import Mellin
import IntervalSplit
import ExplicitRows
import RescaleRows
import ContinuousMellin
import RescaleIntervals
import MainIntegral
import PhysicalBounds
import Theorem11
import ReturnBridge
import MomentGerm
import PaperConstruction
import SideSpectrum
import SideSequence
import FiveConvolution
import ThreeEstimates
import SideWeights
import CentralLayers
import PoissonLaw
import CentralLaplace
import SideJet
import SideWindows
import ScalarEstimates
import ProfileDecay
import Assembly11
import CentralSeries
import CentralVolterra
import WeightedPerturbation
import AnalyticWindow
import CubicalPrep
import ConvexHomeos
import SideBaseline
import SideMotion
import ReturnLaw
import CentralBranch
import CentralProfile
import CubicalSperner
import UnitCubeFixed
import BetaBridge
import CentralLevels
import CentralEquation
import Brouwer
import SideDisplacement
import SideTransport
import FejerBands
import CylinderFourier
import SectionTen
import SideContraction
import SideLemma
import Reductions
import CentralShape
import CentralSmooth
import CentralProduct
import CentralGaussian
import NineBands
import UnitHaar
import CentralIBP
import CentralDecay
import UnitDensity
import CentralTransform
import CentralLower
import NinePicard
import NineAnalytic
import NineSamples
import CentralWindow
import CentralConclusion
import FejerFixed
import SiteTree
import SiteRealization
import NineQ
import NineCorrection
import SiteScale
import DiscreteBall
import SiteSamples
import NineConvolution
import NineMultiplier
import NineSampleBound
import RieszDigits
import SparseSpectrum
import RieszProduct
import DiscreteEquation
import BandConstruction
import NineSymbol
import NineTaper
import NineCutoffs
import RieszResponse
import RieszFactors
import DensityLayer
import SiteRelations
import SiteGeometry
import SiteSeparation
import SiteLevel
import SiteLift
import SiteFamily
import NineTree
import SevenSymbols
import CyclicModes
import CyclicCutoff
import CyclicBand
import SiteSigns
import SiteNet
import SiteBalance
import CyclicFourth
import CyclicClip
import CyclicRestore
import SiteDensity
import SiteTails
import SiteWeights
import SevenCost
import NineBudget
import NineNormal
import NineRearrange
import NineGrid
import CircleKernels
import SiteRatios
import SiteFrequencies
import SiteReadiness
import DensityTail
import RateCalculus
import DensityInputs
import DensityChanges
import DensityFactors
import DensityRealization
import EnvelopeSeries
import EnvelopeBasic
import NineLayout
import NineLevels
import NineSampling
import NineLinear
import EnvelopeBudget
import EnvelopePeak
import EnvelopeAbsorption
import OtherTails
import OtherMixing
import OtherBounds
import Lean.Util.CollectAxioms

open Lean Elab Command

#check AbsoluteMoment.Atomic.theorem11_of_band_estimates
#print axioms AbsoluteMoment.Atomic.theorem11_of_band_estimates
#print AbsoluteMoment.Atomic.BandInput
#print AbsoluteMoment.Atomic.LineBounds
#print axioms IntegerBands.solve_discrete
#print axioms SectionNine.System.Estimates.outputs
#check AbsoluteMoment.Atomic.theorem11_of_harmonics
#print axioms AbsoluteMoment.Atomic.theorem11_of_harmonics
#print axioms AbsoluteMoment.Atomic.Side.side_lemma
#print axioms AbsoluteMoment.Atomic.Central.central_equation
#print axioms AbsoluteMoment.Atomic.Central.central_lemma
#print axioms AbsoluteMoment.Atomic.Theorem11.finite_moments
#print axioms AbsoluteMoment.Atomic.counterexample_of_harmonics
#print AbsoluteMoment.Atomic.HarmonicConstruction
#print axioms IntegerBands.fejer_fixed
#print axioms SectionTen.returns
#print AbsoluteMoment.Atomic.Theorem11
#print AbsoluteMoment.Atomic.PaperLaw
#print AbsoluteMoment.Atomic.Construction.ReturnsLemma
#print AbsoluteMoment.Atomic.Construction.CentralLemma
#print AbsoluteMoment.Atomic.Construction.SideLemma
#check AbsoluteMoment.Atomic.theorem11_of_three_lemmas
#print axioms AbsoluteMoment.Atomic.theorem11_of_three_lemmas
#print axioms AbsoluteMoment.Atomic.Theorem11.original
#print AbsoluteMoment.ExactLaw
#print AbsoluteMoment.Atomic.Counterexample
#print axioms AbsoluteMoment.Atomic.counterexample_of_interval_estimates
#print axioms AbsoluteMoment.UniformCorrection.correction_from_bands
#print axioms AbsoluteMoment.Atomic.no_cramer
#print axioms AbsoluteMoment.Atomic.baseFive_of_interval_estimates
#print axioms AtomicMellin.return_power_law_iff
#print axioms SignedGrid.reflected_grid
#print axioms MellinSampling.real_grid

/- Inspect every declaration from these sources, including private results,
    then walk their proof dependencies. This is separate from kernel replay. -/
run_cmd do
  let env ← getEnv
  let modules := #[`ExactObservations, `AtomicAssembly, `UniformCorrection, `AtomicSupport, `Bilateral, `Sampling, `Mellin, `IntervalSplit, `ExplicitRows, `RescaleRows, `ContinuousMellin, `RescaleIntervals, `MainIntegral, `PhysicalBounds, `Theorem11, `ReturnBridge, `MomentGerm, `PaperConstruction, `SideSpectrum, `SideSequence, `FiveConvolution, `ThreeEstimates, `SideWeights, `CentralLayers, `PoissonLaw, `CentralLaplace, `SideJet, `SideWindows, `ScalarEstimates, `ProfileDecay, `Assembly11, `CentralSeries, `CentralVolterra, `WeightedPerturbation, `AnalyticWindow, `CubicalPrep, `ConvexHomeos, `SideBaseline, `SideMotion, `ReturnLaw, `CentralBranch, `CentralProfile, `CubicalSperner, `UnitCubeFixed, `BetaBridge, `CentralLevels, `CentralEquation, `Brouwer, `SideDisplacement, `SideTransport, `FejerBands, `CylinderFourier, `SectionTen, `SideContraction, `SideLemma, `Reductions, `CentralShape, `CentralSmooth, `CentralProduct, `CentralGaussian, `NineBands, `UnitHaar, `CentralIBP, `CentralDecay, `UnitDensity, `CentralTransform, `CentralLower, `NinePicard, `NineAnalytic, `NineSamples, `CentralWindow, `CentralConclusion, `FejerFixed, `SiteTree, `SiteRealization, `NineQ, `NineCorrection, `SiteScale, `DiscreteBall, `SiteSamples, `NineConvolution, `NineMultiplier, `NineSampleBound, `RieszDigits, `SparseSpectrum, `RieszProduct, `DiscreteEquation, `BandConstruction, `NineSymbol, `NineTaper, `NineCutoffs, `RieszResponse, `RieszFactors, `DensityLayer, `SiteRelations, `SiteGeometry, `SiteSeparation, `SiteLevel, `SiteLift, `SiteFamily, `NineTree, `SevenSymbols, `CyclicModes, `CyclicCutoff, `CyclicBand, `SiteSigns, `SiteNet, `SiteBalance, `CyclicFourth, `CyclicClip, `CyclicRestore, `SiteDensity, `SiteTails, `SiteWeights, `SevenCost, `NineBudget, `NineNormal, `NineRearrange, `NineGrid, `CircleKernels, `SiteRatios, `SiteFrequencies, `SiteReadiness, `DensityTail, `RateCalculus, `DensityInputs, `DensityChanges, `DensityFactors, `DensityRealization, `EnvelopeSeries, `EnvelopeBasic, `NineLayout, `NineLevels, `NineSampling, `NineLinear, `EnvelopeBudget, `EnvelopePeak, `EnvelopeAbsorption, `OtherTails, `OtherMixing, `OtherBounds]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut decls := #[]
  let mut counts := Array.replicate modules.size 0
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if let some j := modules.idxOf? env.allImportedModuleNames[i.toNat]! then
        if ci matches .axiomInfo _ then
          throwError "Project axiom {n}"
        counts := counts.modify j (· + 1)
        decls := decls.push n
  for mod in modules, n in counts do
    if n == 0 then throwError "No declarations found for {mod}"
    logInfo m!"{mod} {n}"
  let (_, state) := ((decls.forM CollectAxioms.collect).run env).run {}
  for a in state.axioms do
    unless allowed.contains a do throwError "Unexpected transitive axiom {a}"
  logInfo m!"Checked {decls.size} project declarations, axioms {state.axioms}"
