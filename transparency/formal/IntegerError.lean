import CircleAssembly

/-!
# Lemma 8.1 before the fixed point estimate

The main proof bounds the error by three quarters of the trial radius.
Here we retain the powers of N in the level, exterior and zero-mode
estimates, and combine them in the form used in the paper.
-/

noncomputable section
namespace IntegerError
open IntegerBands SectionSeven SectionEight SectionNine
open SectionFive (Scale)
open scoped Topology

private def impulse (c : ℂ) (k : ℤ) : ℂ := if k = 0 then c else 0

/-- A single constant mode contributes only the value of the cutoff at zero. -/
private lemma impulse_bound {c : ℂ} {D : ℝ} (hc : ‖c‖ ≤ D) :
    BandBound partition (bandConstant * D) (impulse c) := by
  intro k y
  have hz : (0:ℤ) ∈ index k := by
    rw [index,Finset.mem_Icc]
    have : (0:ℤ) ≤ 2*2^k := by positivity
    omega
  have hb : ‖cutoff partition k 0‖ ≤ bandConstant := by
    by_cases he : cutoff partition k 0 = 0
    · rw [he,norm_zero]; exact bandConstant_pos.le
    exact (partition_bands.smooth k).value (partition_bands.in_window he)
  rw [test,poly,Finset.sum_eq_single_of_mem 0 hz]
  · simp only [piece,impulse,if_true,Int.cast_zero,norm_mul,wave_norm,mul_one]
    exact mul_le_mul hb hc (norm_nonneg _) bandConstant_pos.le
  · intro i _ hi
    simp [piece,impulse,hi]

/-- One constant works simultaneously for every grid and every trial sequence. -/
def errorConstant := 4 * signConstant + exteriorConstant + 60 * bandConstant

private lemma combine {N : ℝ} (hN : 0 < N) :
    2 * signConstant / N^30 * 2 + exteriorConstant / N^100 +
        bandConstant * (60 / N^100) ≤
      errorConstant * (1 / N^100 + N^10 * (1 / N^20)^2) := by
  have h : N^10 * (1 / N^20)^2 = 1 / N^30 := by field_simp
  rw [h, errorConstant]
  have ha := signConstant_pos
  have hb := exteriorConstant_nonneg
  have hc := bandConstant_pos
  have h1 : 0 ≤ 4*signConstant/N^100 := by positivity
  have h2 : 0 ≤ exteriorConstant/N^30 := by positivity
  have h3 : 0 ≤ 60*bandConstant/N^30 := by positivity
  simp only [div_eq_mul_inv] at *
  linarith only [h1,h2,h3]

/-- The two conclusions of Lemma 8.1. The signs and density assumptions
are the feasibility conditions of Sections 5 and 6. The displacement
is the actual inverse Fourier sum used in the construction. -/
theorem integer_band_rate (S : Scale) {s : S.Signs} {J : ℝ} {u : Seq}
    (hu : u ∈ admissible partition (1/(S.N:ℝ)^20))
    (h : S.DensityInputs J (displacement S u)) (hs : S.Balanced s) :
    let F := normalized J S.U (envelope S.W S.v) (S.eta s J (displacement S u))
    RealSequence F ∧
    BandBound partition
      (errorConstant * (1/(S.N:ℝ)^100 + (S.N:ℝ)^10 * (1/(S.N:ℝ)^20)^2)) (F - u) := by
  letI := h.probability hs
  intro F
  refine ⟨normalized_real h.J_pos S.envelope_even _, ?_⟩
  let O := outsideSum S s J (displacement S u)
  let a := ∑' ℓ, ∑ τ : Bool, phaseRatio S.v ℓ τ * P S.W S.v ℓ τ 0
  let b := (Scale.Wstar:ℂ) / (envelope S.W S.v 0:ℂ)
  let e := fun ℓ => exactLevel S s J (displacement S u) ℓ -
    modelImpulse S ℓ - mainLinear S u ℓ
  have hsum (i : ℤ) : HasSum (fun ℓ => e ℓ i) ((F-O-impulse a-u) i) := by
    have hm : HasSum (fun ℓ => modelImpulse S ℓ i) (impulse a i) := by
      by_cases hi : i = 0
      · subst i
        simpa only [modelImpulse, impulse, if_true, a] using S.zero_mode_summable.hasSum
      simp only [modelImpulse,impulse,if_neg hi]
      exact hasSum_zero
    exact ((level_sum S h hs i).sub hm).sub (mainLinear_sum S u i)
  have hgrid : BandBound partition (2 * signConstant / (S.N:ℝ)^30 * 2)
      (F-O-impulse a-u) := by
    intro k y
    have he := level_bound S hu h hs (displacement_small S hu) k y
    have hw := (S.level_summable k).mul_left (2 * signConstant / (S.N:ℝ)^30)
    rw [← (hasSum_test (u:=e) hsum partition k y).tsum_eq]
    have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hw
    refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum he hw).trans ?_)
    rw [(S.level_summable k).tsum_mul_left]
    have := signConstant_pos
    exact mul_le_mul_of_nonneg_left (S.level_budget k) (by positivity)
  have hout : BandBound partition (exteriorConstant/(S.N:ℝ)^100)
      (O - impulse b) := outside_bands h hs
  have hzero := impulse_bound (c := a+b) S.zero_mode
  have hsplit : F-u = (F-O-impulse a-u) + (O-impulse b) + impulse (a+b) := by
    have hab : impulse (a+b) = impulse a + impulse b := by
      funext k
      by_cases hk : k = 0 <;> simp [impulse, hk]
    rw [hab]
    abel
  rw [hsplit]
  exact ((hgrid.add hout).add hzero).mono (combine S.real_pos)

/-- Lemma 8.1, with all scale and density bounds discharged uniformly.
The threshold is chosen before the signs, exponent and sequence. -/
theorem lemma8_1 :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N →
      ∀ (s : S.Signs), S.Balanced s → ∀ (J : ℝ), (S.N:ℝ)^200 ≤ J →
      ∀ u ∈ admissible partition (1/(S.N:ℝ)^20),
      let F := normalized J S.U (envelope S.W S.v) (S.eta s J (displacement S u))
      RealSequence F ∧
      BandBound partition (C * (1/(S.N:ℝ)^100 + (S.N:ℝ)^10 * (1/(S.N:ℝ)^20)^2))
        (F - u) := by
  obtain ⟨Nd, hd⟩ := exists_nat_ge deltaConstant
  obtain ⟨Nr, hr⟩ := Scale.eventually_ready
  obtain ⟨Nv, hv⟩ := Scale.eventually_largeDensity
  have hC : 0 < errorConstant := by
    have := signConstant_pos
    have := bandConstant_pos
    have := exteriorConstant_nonneg
    unfold errorConstant
    positivity
  refine ⟨errorConstant, hC, Nd+Nr+Nv, ?_⟩
  intro S hS s hs J hJ u hu
  have hN : deltaConstant ≤ S.N := hd.trans (Nat.cast_le.mpr (by omega))
  have hδ := AbsoluteMoment.Atomic.admissible_of_small deltaConstant_pos.le hN
    (displacement_small S hu)
  exact integer_band_rate S hu ⟨hr S (by omega), hv S (by omega), hJ, hδ⟩ hs

#print axioms lemma8_1

end IntegerError
