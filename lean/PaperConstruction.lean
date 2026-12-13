import Theorem11
import PhysicalBounds
import MomentGerm
import RescaleRows
import MainIntegral

/-!
# Section 2. The law constructed from the three Fourier profiles

The same Fourier coefficients determine all the masses. Both limits in
the moment assertion concern the law already fixed by those coefficients.
-/

noncomputable section
namespace AbsoluteMoment.Atomic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Real Topology

variable {σ : ℝ} {ν : ℝ → FiveResidue → ℝ} {Φ : ℝ → ℝ} {Ψ : ℝ → ℂ}

theorem AtomicLaw.central_germ {X : ProbabilityMeasure ℝ}
    (hlaw : AtomicLaw X baseFive σ (mainCells (scaledCentral σ Φ) ν))
    (hσ : 0 < σ) (hν : ResidueData ν) (hc : Continuous Φ) (h0 : Φ 0 = 1) :
    ∀ᶠ t in 𝓝 0, charFun (X : Measure ℝ) t = (Φ t : ℂ) := by
  have hn : ∀ᶠ t in 𝓝 0, Φ t ≠ 0 :=
    hc.continuousAt.eventually_ne (by rw [h0]; norm_num)
  have hd : Tendsto (fun t : ℝ => t / σ) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).div_const σ |>.tendsto
  filter_upwards [hn, hd.eventually (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos)
    Real.pi_pos)] with t ht hlt
  have he : mainCells (scaledCentral σ Φ) ν (t/σ) = (Φ t : ℂ) := by
    simpa only [Int.cast_zero, mul_zero, zero_add, hν.zero, mul_one, scaledCentral,
      mul_div_cancel₀ _ hσ.ne'] using
      mainCells_apply (scaledCentral σ Φ) ν 0 (t/σ) hlt.1.le hlt.2
  have hn' : mainCells (scaledCentral σ Φ) ν (t/σ) ≠ 0 := by
    rw [he]
    exact Complex.ofReal_ne_zero.mpr ht
  simpa only [mul_div_cancel₀ _ hσ.ne', he] using hlaw.main (t/σ) hn'

/-- The cutoffs come from pointwise estimates on the actual inverse transforms.
The integrability and the value of each moment are both conclusions. -/
theorem paperLaw_of_profiles {j r : ℕ} {b : Budget (4*j+6) r}
    (hσ : 1 ≤ σ) (hΦ : Continuous Φ) (h0 : Φ 0 = 1)
    (ht : (fun w => Φ w - Real.exp (-w^2/2)) =O[𝓝 0] (fun w : ℝ => |w|^(4*j+5)))
    (hφ : CentralData (scaledCentral σ Φ)) (hν : ResidueData ν) (hΨ : SideData Ψ)
    (hnr : ∃ q, (residueTransform ν q 0).im ≠ 0)
    (hi : ∀ n : ℕ, 0 < n → Integrable (defect σ n (mainCells (scaledCentral σ Φ) ν)))
    (hcorr : ∀ n : ℕ, 0 < n → Integrable (side n (sideCells Ψ ν)) ∧
      (∫ t, side n (sideCells Ψ ν) t) =
        (-σ * (∫ t, defect σ n (mainCells (scaledCentral σ Φ) ν) t) / 2) / σ)
    (hd : Decay σ b (centralBracket σ (scaledCentral σ Φ))
      (residueBracket σ (scaledCentral σ Φ) ν) (sideBracket σ Ψ)) :
    ∃ X : ProbabilityMeasure ℝ, PaperLaw j σ X := by
  have hσ0 : 0 < σ := by linarith
  have hw : ∀ u, 0 < cellWeight σ ν u := fun u => div_pos (hν.positive 0 u) hσ0
  have hs : Summable (cellWeight σ ν) := (hν.mass 0).summable.div_const σ
  let R := explicitRows hσ0 hφ hν hΨ
    (fun n => -σ * (∫ t, defect σ n (mainCells (scaledCentral σ Φ) ν) t) / 2)
    hcorr (hd.positive hσ0) (hd.half hσ0)
    (hd.envelope hσ _ (fun u => (hw u).le) hs)
  obtain ⟨X, P, hpair, hmeasure⟩ := lawPair_of_rows_mass fiveRep fiveRep_zero hσ0 _ hi R
  rw [range_loc_fiveRep] at hpair
  have hmain := hpair.paper
  have hnon : ∃ t, (mainCells (scaledCentral σ Φ) ν t).im ≠ 0 := by
    obtain ⟨q,hq⟩ := hnr
    exact ⟨2*π*q, by rwa [mainCells_grid hφ]⟩
  have hequiv (k : ℕ) := scaled_mass_integrable_pow_iff (x := loc fiveRep)
    (hd.mass_pos hσ0 hw) (inv_ne_zero hσ0.ne') k
  refine ⟨X, ?_, ?_, hmain.asymmetric hnon, hpair.observations, ?_, ?_, ?_⟩
  · exact (mem_ae_iff_prob_eq_one hmain.countable.measurableSet).mp hmain.concentrated
  · intro y hy
    have he : σ * (y / σ) = y := mul_div_cancel₀ _ hσ0.ne'
    exact lt_of_lt_of_le (hmain.positive (y/σ) (by rwa [he]))
      (measure_mono (singleton_subset_iff.mpr he))
  · intro k hk
    have hi' : Integrable (fun t : ℝ => t^k) (X : Measure ℝ) := by
      rw [hmeasure]
      exact (hequiv k).mpr (hd.sum_moments hσ hw hs (by omega))
    exact ⟨hi', moment_eq_gaussian (by omega : k < 4*j+5) hi'
      (hmain.central_germ hσ0 hν hΦ h0) ht⟩
  · apply cutoff_of_not_integrable
    rw [hmeasure]
    exact mt (hequiv _).mp (hd.next_not_summable hσ hw rfl)
  · obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (hmain.central_germ hσ0 hν hΦ h0)
    refine ⟨ε,hε,fun t ht => ?_⟩
    rw [he (show dist t 0 < ε by simpa using ht), Complex.ofReal_im]

#print axioms paperLaw_of_profiles

end AbsoluteMoment.Atomic
