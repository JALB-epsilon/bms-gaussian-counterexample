import ProfileDecay

/-!
# Theorem 1.1 from the three Fourier lemmas

This is the logical endpoint of Section 2. The assumptions below are
existence statements for profiles, on common scales. The residual is
computed from the first two profiles and then corrected by a single
third profile. The estimates imply all positivity, normalization,
moment and iid-sum conclusions for the resulting law.
-/

noncomputable section
namespace AbsoluteMoment.Atomic
namespace Construction

open MeasureTheory Set Filter ReturnBridge
open scoped Real Topology

def residual (σ : ℝ) (Φ : ℝ → ℝ) (ν : ℝ → FiveResidue → ℝ) (n : ℕ) : ℝ :=
  -σ * (∫ t, defect σ n (mainCells (scaledCentral σ Φ) ν) t) / 2

variable {j : ℕ} {σ cD C₀ C₁ c C : ℝ} {Φ : ℝ → ℝ}
  {ν : ℝ → FiveResidue → ℝ} {M : FiveResidue → ℝ → ℝ}

theorem estimate_residual (hσ : 1 < σ) (hW : window σ ≤ σ)
    (hC₀ : 0 ≤ C₀) (hC' : 1 + 2*C₀ ≤ σ)
    (hν : ReturnEstimates j cD C₀ C₁ σ ν M) (hΦ : CentralEstimates j cD c C σ Φ)
    (n : ℕ) (hn : 0 < n) :
    Integrable (defect σ n (mainCells (scaledCentral σ Φ) ν)) ∧
    |residual σ Φ ν n| ≤ 1 / σ^(9*n) := by
  obtain ⟨hi, he, hc, hr⟩ := main_integral_scaled (C := 1+2*C₀) (W := window σ)
    (A := amplitude σ) (c := cD) (J := order j) (α := alpha j)
    hn hσ rfl (by unfold window; positivity) hW hC₀ (by linarith) (by unfold alpha; omega)
    Φ (residueTransform ν) (mainCells (scaledCentral σ Φ) ν)
    hΦ.continuous hΦ.unit hΦ.support hΦ.germ
    hν.data.continuousTransform hν.data.zero hν.data.norm_le (residue_conj hν.data)
    (mainCells_apply (scaledCentral σ Φ) ν) (hΦ.equation n hn) (hν.estimate n hn)
  refine ⟨hi, residual_bound hn hσ.le (by linarith) hC' hW ?_⟩
  exact join_estimates (by linarith) (by linarith) he hc hr

theorem side_correction {B : ℕ} {G : ℝ → ℂ} {C₂ : ℝ} {r : ℕ → ℝ}
    (hσ : 3 ≤ σ) (hν : ResidueData ν)
    (hG : SideEstimates B C₂ σ (fun q => residueTransform ν q 0) r G)
    (n : ℕ) (hn : 0 < n) :
    Integrable (side n (sideCells (scaledSide σ (delta σ) G) ν)) ∧
    (∫ t, side n (sideCells (scaledSide σ (delta σ) G) ν) t) = r n / σ := by
  have hΨ := scaledSide_data hσ (delta σ) hG.continuous hG.support
  have hz := fun q => hν.norm_le q 0
  apply side_integral hn (scaledSide σ (delta σ) G) _ _ hΨ.continuous _ hz
    (sideCells_apply _ _)
  · exact side_scaled hσ G _ hG.continuous hG.support hz hn (hG.equation n hn)
  · intro v h
    exact hΨ.support v (by rw [mem_Icc]; rcases h with h|h <;> intro h' <;> linarith [h'.1, h'.2])

/-- For each fixed j satisfying the three inputs, all sufficiently large
scales σ work. The existential quantifier for the law is inside that
for σ and outside the quantifier for the observation time. -/
theorem eventual_paperLaw (hR : ReturnsLemma j) (hC : CentralLemma j)
    (hS : SideLemma (smooth j)) :
    ∀ᶠ σ : ℝ in atTop, 1 < σ ∧ ∃ μ : ProbabilityMeasure ℝ, PaperLaw j σ μ := by
  obtain ⟨cD, C₀, C₁, hD, hC₀, hC₁, hR⟩ := hR
  obtain ⟨c, C, hc, hC, hF⟩ := hC cD hD
  obtain ⟨C₂, hC₂, hS⟩ := hS
  filter_upwards [hR, hF, hS, eventually_ge_atTop (1+2*C₀),
    eventually_fits j hD hc (C₁*C+2*C₂)] with σ hr hf hs hσ hfit
  obtain ⟨ν, M, hν⟩ := hr
  obtain ⟨Φ, hΦ⟩ := hf
  have hres := estimate_residual hfit.big hfit.narrow.le hC₀ hσ hν hΦ
  obtain ⟨G, hG⟩ := hs (fun q => residueTransform ν q 0)
    (hν.data.zero 0) (fun q => hν.data.norm_le q 0)
    (residual σ Φ ν) (fun n hn => (hres n hn).2)
  have hσ3 : 3 ≤ σ := by linarith [hfit.large]
  have hφ := scaledCentral_data hfit.pos hfit.narrow hΦ.continuous hΦ.origin hΦ.even hΦ.support
  have hΨ := scaledSide_data hσ3 (delta σ) hG.continuous hG.support
  have hd := sampled_decay hfit hD hc hC hC₁ hC₂ hΦ hν hG
  exact ⟨hfit.big, paperLaw_of_profiles hfit.big.le hΦ.continuous hΦ.origin hΦ.germ
    hφ hν.data hΨ hν.nonreal (fun n hn => (hres n hn).1)
    (side_correction hσ3 hν.data hG) hd⟩

end Construction

open Construction Filter MeasureTheory
open scoped Real

/-- The precise quantified statement follows from Lemmas 2.1, 2.2 and 2.3,
each stated in the form used by the main construction. -/
theorem theorem11_of_three_lemmas
    (returns : ∀ᶠ j : ℕ in atTop, ReturnsLemma j)
    (central : ∀ᶠ j : ℕ in atTop, CentralLemma j)
    (side : ∀ᶠ j : ℕ in atTop, SideLemma (smooth j)) :
    Theorem11 := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (returns.and (central.and side))
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨hr,hc,hs⟩ := hj₀ j hj
  exact (eventual_paperLaw hr hc hs).exists

/-- The rescaled statement has the normalization of the original question. -/
theorem Theorem11.original (h : Theorem11) :
    ∃ P : ProbabilityMeasure ℝ, Counterexample P := by
  obtain ⟨j₀,hj⟩ := h
  obtain ⟨σ,hσ,μ,hμ⟩ := hj j₀ le_rfl
  exact ⟨_, hμ.original hσ⟩

#print axioms theorem11_of_three_lemmas
#print axioms Theorem11.original

end AbsoluteMoment.Atomic

