import FinalTarget
import Mathlib.Tactic
import Lean.Util.CollectAxioms
import CompareWalk

/-!
# Independent conversion from the finite-product statement

The transfer proof uses mathlib and the hypothesis in its type. The only
construction result used below is the final application to the checked statement.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

theorem pathSpaceTransfer (h : MathlibWalkAudit.Statement) : FinalTarget := by
  obtain ⟨j₀, hj⟩ := h
  refine ⟨j₀, fun j hj' => ?_⟩
  obtain ⟨σ, μ, hσ, hp, hmass, hatom, _, _, hasym, hnong, _, _, hsum, hmom, hinf, _⟩ :=
    hj j hj'
  letI : IsProbabilityMeasure μ := hp
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have hi : iIndepFun (fun i : ℕ => fun x : ℕ → ℝ => x i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ)
      (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hl (i : ℕ) : HasLaw (fun x : ℕ → ℝ => x i) μ P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).hasLaw
  have transfer (s : Set ℝ) (hs : MeasurableSet s) :
      P {x | x 0 ∈ s} = μ s := by
    rw [← (hl 0).map_eq, Measure.map_apply (measurable_pi_apply 0) hs]
    rfl
  refine ⟨σ, μ, P, hσ, hp, inferInstance, hi, fun i => (hl i).map_eq, ?_, hasym, hnong,
          ?_, ?_, ?_, ?_, ?_⟩
  · intro S A hA
    refine (hi.measure_inter_preimage_eq_mul S (sets := A) hA).trans ?_
    refine Finset.prod_congr rfl ?_
    intro i hiS
    rw [← (hl i).map_eq, Measure.map_apply (measurable_pi_apply i) (hA i hiS)]
  · let Λ := Set.range (fun p : ℤ × ℕ => (p.1 : ℝ)/(5 : ℝ)^p.2)
    let A := (fun z : ℝ => σ * z) ⁻¹' Λ
    have hA : MeasurableSet A := (Set.countable_range _).measurableSet.preimage (by fun_prop)
    have h₁ : {x : ℕ → ℝ | ∃ (m : ℤ) (r : ℕ), σ * x 0 = (m : ℝ)/(5 : ℝ)^r} =
        {x | x 0 ∈ A} := by
      ext z
      constructor
      · rintro ⟨m,r,h⟩
        exact ⟨(m,r), h.symm⟩
      · rintro ⟨⟨m,r⟩,h⟩
        exact ⟨m,r,h.symm⟩
    have h₂ : A = {z | ∃ (r : ℕ) (m : ℤ), (5:ℝ)^r * (σ*z) = (m:ℝ)} := by
      ext z
      constructor
      · rintro ⟨⟨m,r⟩,h⟩
        refine ⟨r,m,?_⟩
        change (m:ℝ)/(5:ℝ)^r = σ*z at h
        rw [← h, mul_div_cancel₀ _ (by positivity)]
      · rintro ⟨r,m,h⟩
        refine ⟨(m,r),?_⟩
        change (m:ℝ)/(5:ℝ)^r = σ*z
        rw [← h, mul_div_cancel_left₀ _ (by positivity)]
    rw [h₁, transfer A hA, h₂, hmass]
  · intro m r
    let z := (m:ℝ) / (5:ℝ)^r / σ
    have hz : σ*z = (m:ℝ) / (5:ℝ)^r := mul_div_cancel₀ _ (by linarith)
    have hm : 0 < μ {z} := (hatom z).mpr ⟨r,m, by rw [hz,mul_div_cancel₀ _ (by positivity)]⟩
    rw [← transfer {z} (measurableSet_singleton z)] at hm
    refine hm.trans_le (measure_mono ?_)
    intro x hx
    change x 0 = z at hx
    change σ * x 0 = _
    rwa [hx]
  · intro n hn
    let prefixMap : (ℕ → ℝ) → (Fin n → ℝ) := fun x i => x i.val
    have finiteInd : iIndepFun (fun i : Fin n => fun x : ℕ → ℝ => x i.val) P :=
      hi.precomp Fin.val_injective
    have hm : MeasurePreserving prefixMap P (Measure.pi (fun _ : Fin n => μ)) := by
      refine ⟨by unfold prefixMap; fun_prop, ?_⟩
      have he := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (hl i.val).aemeasurable)).mp finiteInd
      simp_rw [fun i => (hl i).map_eq] at he
      exact he
    obtain ⟨hfinite,hs⟩ := hsum n hn
    have hI : Integrable (fun x => |∑ i ∈ Finset.range n, x i|) P := by
      simp_rw [Finset.sum_range]
      exact hm.integrable_comp_of_integrable hfinite
    have hE : (∫ x, |∑ i ∈ Finset.range n, x i| ∂P) =
        Real.sqrt (2 * (n:ℝ) / Real.pi) := by
      simp_rw [Finset.sum_range]
      exact (hm.hasLaw.integral_comp hfinite.aestronglyMeasurable).trans hs
    refine ⟨hI,hE,?_,?_⟩
    · simp_rw [← Finset.mul_sum, abs_mul]
      exact hI.const_mul _
    · simp_rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (Real.pi / 2))]
      rw [integral_const_mul, hE, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [Real.pi_ne_zero]
  · intro k hk
    obtain ⟨hμ,hg,he⟩ := hmom k (by omega)
    exact ⟨((hl 0).measurePreserving (measurable_pi_apply 0)).integrable_comp_of_integrable hμ,
      hg, ((hl 0).integral_comp hμ.aestronglyMeasurable).trans he⟩
  · exact ((hl 0).lintegral_comp (f := fun t : ℝ => ENNReal.ofReal (|t|^(4*j+5)))
      (by fun_prop)).trans hinf

#print axioms pathSpaceTransfer

theorem semanticCrosscheck : FinalTarget :=
  pathSpaceTransfer MathlibWalkAudit.check_statement

#print axioms semanticCrosscheck

-- Fail if the new target uses a project definition or its proof needs an extra axiom.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let .defnInfo target ← getConstInfo `FinalTarget
    | throwError "Expected the mathlib-only target definition"
  for ref in target.value.getUsedConstants do
    let some i := env.getModuleIdxFor? ref | throwError "Missing source for {ref}"
    let origin := env.allImportedModuleNames[i.toNat]!.getRoot
    if origin == `FinalTarget then
      -- Lean extracts proofs of Nat.AtLeastTwo when it elaborates the real numerals 2 and 5.
      let .thmInfo numeral ← getConstInfo ref | throwError "Unexpected local term {ref}"
      unless numeral.type.isAppOf `Nat.AtLeastTwo do
        throwError "Unexpected local proof {ref}"
    else unless #[`Init, `Mathlib].contains origin do
      throwError "Unexpected dependency {ref} in FinalTarget"
  let .thmInfo proof ← getConstInfo `semanticCrosscheck
    | throwError "Expected a checked proof"
  unless proof.type.isConstOf `FinalTarget do
    throwError "Expected a closed proof of FinalTarget"
  let axioms ← collectAxioms `semanticCrosscheck
  for ax in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked the closed path-space theorem with axioms {axioms}"
