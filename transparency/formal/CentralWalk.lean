import CentralLimit
import RealMoments
import CircleEvidence

/-!
# The local asymptotic for the characteristic function in Section 1

We retain the local equality with the profile when extracting the law
in PaperConstruction and Assembly1. This gives the asymptotic equivalent
for the same law that satisfies Theorem 1.
-/

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal Real Topology
open AbsoluteMoment.Atomic AbsoluteMoment.Atomic.Construction
open AbsoluteMoment.Atomic.Central ReturnBridge CentralLimit

noncomputable section
namespace CentralWalk

/-- The law of Theorem 1, the local equivalent for its characteristic
function, all finite real orders below the cutoff, and both asymptotics of Section 3 hold together. -/
theorem walk_with_moments :
    ∀ᶠ j : ℕ in atTop, ∃ (D : ℝ → ℝ) (cD : ℝ), 0 < cD ∧
      ∀ᶠ σ : ℝ in atTop, 1 < σ ∧ ∃ μ : ProbabilityMeasure ℝ,
        PaperLaw j σ μ ∧
        (∀ s : ℝ, 0 ≤ s → s < 4*(j:ℝ)+5 →
          Integrable (fun x : ℝ => |x|^s) (μ : Measure ℝ)) ∧
        (∀ᶠ t in 𝓝 0, charFun (μ : Measure ℝ) t = (center j D cD σ t : ℂ)) ∧
        0 < loss (order j) (kappa j cD σ) ∧
        ((fun t => charFun (μ : Measure ℝ) t - (Real.exp (-t^2/2) : ℂ)) ~[𝓝 0]
          (fun t : ℝ => ((-loss (order j) (kappa j cD σ) * |t|^(alpha j) : ℝ) : ℂ))) ∧
        Tendsto (fun n : ℕ => √(n:ℝ) * ∫ w, center j D cD σ w ^ n)
          atTop (𝓝 (√(2*π))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(order j + 1/2) *
          centralIntegral (center j D cD σ) σ n)
          atTop (𝓝 (-returnConstant j cD σ * √(2*π) / σ)) := by
  filter_upwards [returns_lemma, eventually_ge_atTop (1:ℕ)] with j hR hj
  obtain ⟨cD, C₀, C₁, hD, hC₀, hC₁, hR⟩ := hR
  obtain ⟨D,R,_,hall⟩ := central_asymptotics hj
  obtain ⟨c, C, hc, hC, hF⟩ := hall cD hD
  obtain ⟨C₂, hC₂, hS⟩ := Side.side_lemma (smooth j)
  refine ⟨D, cD, hD, ?_⟩
  filter_upwards [hR, hF, hS, eventually_ge_atTop (1+2*C₀),
    eventually_fits j hD hc (C₁*C+2*C₂)] with σ hr hf hs hσ hfit
  obtain ⟨ν, M, hν⟩ := hr
  let Φ := center j D cD σ
  obtain ⟨_, hΦ, hloss, hlocal, hm, hi⟩ := hf
  have hres := estimate_residual hfit.big hfit.narrow.le hC₀ hσ hν hΦ
  obtain ⟨G, hG⟩ := hs (fun q => residueTransform ν q 0)
    (hν.data.zero 0) (fun q => hν.data.norm_le q 0)
    (residual σ Φ ν) (fun n hn => (hres n hn).2)
  have hσ3 : 3 ≤ σ := by linarith [hfit.large]
  have hφ := scaledCentral_data hfit.pos hfit.narrow hΦ.continuous hΦ.origin hΦ.even hΦ.support
  have hΨ := scaledSide_data hσ3 (delta σ) hG.continuous hG.support
  have hd := sampled_decay hfit hD hc hC hC₁ hC₂ hΦ hν hG
  -- Keep the local equality for the witness given by the Fourier rows.
  have hw : ∀ u, 0 < cellWeight σ ν u := fun u => div_pos (hν.data.positive 0 u) hfit.pos
  have hw' : Summable (cellWeight σ ν) := (hν.data.mass 0).summable.div_const σ
  let rows := explicitRows hfit.pos hφ hν.data hΨ (residual σ Φ ν)
    (side_correction hσ3 hν.data hG) (hd.positive hfit.pos) (hd.half hfit.pos)
    (hd.envelope hfit.big.le _ (fun u => (hw u).le) hw')
  obtain ⟨μ,_,hp,hmeasure⟩ := lawPair_of_rows_mass fiveRep fiveRep_zero hfit.pos _
    (fun n hn => (hres n hn).1) rows
  rw [range_loc_fiveRep] at hp
  have hg := hp.paper.central_germ hfit.pos hν.data hΦ.continuous hΦ.origin
  refine ⟨hfit.big,μ,?_,?_,hg,hloss,?_,hm,hi⟩
  · have he (k : ℕ) := scaled_mass_integrable_pow_iff (x := loc fiveRep)
      (hd.mass_pos hfit.pos hw) (inv_ne_zero hfit.pos.ne') k
    refine ⟨(mem_ae_iff_prob_eq_one hp.paper.countable.measurableSet).mp hp.paper.concentrated,
      ?_,hp.paper.asymmetric ?_,hp.observations,?_,?_,?_⟩
    · intro y hy
      have hy' : σ * (y/σ) = y := mul_div_cancel₀ _ hfit.pos.ne'
      exact (hp.paper.positive (y/σ) (by rwa [hy'])).trans_le
        (measure_mono (singleton_subset_iff.mpr hy'))
    · obtain ⟨q,hq⟩ := hν.nonreal
      exact ⟨2*π*q, by rwa [mainCells_grid hφ]⟩
    · intro k hk
      have hint : Integrable (fun t : ℝ => t^k) (μ : Measure ℝ) := by
        rw [hmeasure]
        exact (he k).mpr (hd.sum_moments hfit.big.le hw hw' (by unfold m; omega))
      exact ⟨hint,moment_eq_gaussian (by unfold alpha; omega : k < alpha j) hint hg hΦ.germ⟩
    · apply cutoff_of_not_integrable
      rw [hmeasure]
      exact mt (he _).mp (hd.next_not_summable hfit.big.le hw rfl)
    · obtain ⟨ε,hε,hg'⟩ := Metric.eventually_nhds_iff.mp hg
      exact ⟨ε,hε,fun t ht => by rw [hg' (show dist t 0 < ε by simpa using ht),Complex.ofReal_im]⟩
  · intro s hs hlt
    rw [hmeasure]
    apply hd.real_moments hfit.big.le hw hw' hs
    unfold m
    push_cast
    linarith
  obtain ⟨u,hu,hu'⟩ := hlocal.exists_eq_mul
  have ht : Tendsto (fun x => (u x : ℂ)) (𝓝 0) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).comp hu
  refine isEquivalent_iff_exists_eq_mul.mpr ⟨_,ht,?_⟩
  filter_upwards [hg, hu'] with t ht h
  rw [ht, ← Complex.ofReal_sub, h, Pi.mul_apply, Pi.mul_apply, Complex.ofReal_mul]

/-- Recover the original asymptotic statement without changing the witnesses. -/
theorem walk_asymptotics :
    ∀ᶠ j : ℕ in atTop, ∃ (D : ℝ → ℝ) (cD : ℝ), 0 < cD ∧
      ∀ᶠ σ : ℝ in atTop, 1 < σ ∧ ∃ μ : ProbabilityMeasure ℝ,
        PaperLaw j σ μ ∧
        (∀ᶠ t in 𝓝 0, charFun (μ : Measure ℝ) t = (center j D cD σ t : ℂ)) ∧
        0 < loss (order j) (kappa j cD σ) ∧
        ((fun t => charFun (μ : Measure ℝ) t - (Real.exp (-t^2/2) : ℂ)) ~[𝓝 0]
          (fun t : ℝ => ((-loss (order j) (kappa j cD σ) * |t|^(alpha j) : ℝ) : ℂ))) ∧
        Tendsto (fun n : ℕ => √(n:ℝ) * ∫ w, center j D cD σ w ^ n)
          atTop (𝓝 (√(2*π))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(order j + 1/2) *
          centralIntegral (center j D cD σ) σ n)
          atTop (𝓝 (-returnConstant j cD σ * √(2*π) / σ)) := by
  filter_upwards [walk_with_moments] with j hj
  obtain ⟨D,cD,hcD,h⟩ := hj
  refine ⟨D,cD,hcD,?_⟩
  filter_upwards [h] with σ hσ
  obtain ⟨hbig, μ, hμ, _, hrest⟩ := hσ
  exact ⟨hbig, μ, hμ, hrest⟩

/-- Section 2.3. One witness satisfies Theorem 1 and all the real-order bounds. -/
theorem theorem1_real_moments :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∃ σ : ℝ, 1 < σ ∧ ∃ μ : ProbabilityMeasure ℝ,
        PaperLaw j σ μ ∧ ∀ s : ℝ, 0 ≤ s → s < 4*(j:ℝ)+5 →
          Integrable (fun x : ℝ => |x|^s) (μ : Measure ℝ) := by
  obtain ⟨j₀, h⟩ := eventually_atTop.1 walk_with_moments
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨_, _, _, hσ⟩ := h j hj
  obtain ⟨σ, hbig, μ, hμ, hm, _⟩ := hσ.exists
  exact ⟨σ, hbig, μ, hμ, hm⟩

#print axioms walk_asymptotics
#print axioms theorem1_real_moments

end CentralWalk
