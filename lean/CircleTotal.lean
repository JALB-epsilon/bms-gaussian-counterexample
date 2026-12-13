import CircleGrid
import SiteZeroMode
import EnvelopeDominant
import ExteriorBands
import DiscreteEquation

/-!
# The full integer-band error from the level estimates

On each level we subtract the constant term at frequency zero and the
uncut linear model. Summing the linear terms recovers the input exactly.
The constant sum cancels the exterior reference mass to order N^(-100).
The finite Fourier test commutes with the remaining level sum, whose
weighted budget is at most two on every band.
-/

noncomputable section
namespace SectionEight

open Filter IntegerBands SectionSeven SectionNine
open SectionFive (Scale)
open scoped Topology


/-- Constant contribution at zero from both signs of one grid. -/
def modelImpulse (S : Scale) (ℓ : ℕ) (i : ℤ) : ℂ :=
  if i = 0 then ∑ τ : Bool, phaseRatio S.v ℓ τ * P S.W S.v ℓ τ 0 else 0

/-- Uncut first variation at an arbitrary integer frequency. -/
def mainLinear (S : Scale) (u : Seq) (ℓ : ℕ) (i : ℤ) : ℂ :=
  ∑ τ : Bool, P S.W S.v ℓ τ i * u i

private def pulse (z : ℂ) (i : ℤ) := if i = 0 then z else 0

private def constantValue (S : Scale) : ℂ :=
  ∑' ℓ, ∑ τ : Bool, phaseRatio S.v ℓ τ * P S.W S.v ℓ τ 0

private def exteriorValue (S : Scale) : ℂ :=
  (Scale.Wstar:ℂ) / (envelope S.W S.v 0:ℂ)

lemma mainLinear_sum (S : Scale) (u : Seq) (i : ℤ) :
    HasSum (fun ℓ => mainLinear S u ℓ i) (u i) := by
  simpa only [mainLinear,←Finset.sum_mul,one_mul] using (S.P_sum i).mul_right (u i)

private lemma modelImpulse_sum (S : Scale) (i : ℤ) :
    HasSum (fun ℓ => modelImpulse S ℓ i) (pulse (constantValue S) i) := by
  by_cases hi : i = 0
  · subst i
    simpa only [modelImpulse,pulse,if_true,constantValue] using S.zero_mode_summable.hasSum
  simp only [modelImpulse,pulse,if_neg hi]
  exact hasSum_zero

private lemma pulse_test (z : ℂ) (k : ℕ) (y : ℝ) :
    ‖test partition k (pulse z) y‖ ≤ bandConstant * ‖z‖ := by
  have hz : (0:ℤ) ∈ index k := by
    rw [index,Finset.mem_Icc]
    have : (0:ℤ) ≤ 2*2^k := by positivity
    omega
  have hc : ‖cutoff partition k 0‖ ≤ bandConstant := by
    by_cases he : cutoff partition k 0 = 0
    · rw [he,norm_zero]; exact bandConstant_pos.le
    exact (partition_bands.smooth k).value (partition_bands.in_window he)
  rw [test,poly,Finset.sum_eq_single_of_mem 0 hz]
  · simp only [piece,pulse,if_true,Int.cast_zero,norm_mul,wave_norm,mul_one]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  · intro i _ hi
    simp [piece,pulse,hi]

private lemma zero_error (S : Scale) :
    BandBound partition (bandConstant * (60 / (S.N:ℝ)^100))
      (pulse (constantValue S) + pulse (exteriorValue S)) := by
  have he : pulse (constantValue S) + pulse (exteriorValue S) =
      pulse (constantValue S + exteriorValue S) := by
    funext i
    by_cases hi : i = 0 <;> simp [pulse,hi]
  rw [he]
  exact fun k y => (pulse_test _ k y).trans
    (mul_le_mul_of_nonneg_left S.zero_mode bandConstant_pos.le)

private lemma level_error {S : Scale} {C : ℝ} (hC : 0 ≤ C)
    (realLevel : ℕ → Seq) (F u : Seq)
    (hlevel : ∀ k y ℓ,
      ‖test partition k (realLevel ℓ - modelImpulse S ℓ - mainLinear S u ℓ) y‖ ≤
        C/(S.N:ℝ)^30 * levelWeight S.n S.E k ℓ)
    (hsum : ∀ i, HasSum (fun ℓ => realLevel ℓ i) (F i)) :
    BandBound partition (C/(S.N:ℝ)^30 * 2) (F - pulse (constantValue S) - u) := by
  let e : ℕ → Seq := fun ℓ => realLevel ℓ - modelImpulse S ℓ - mainLinear S u ℓ
  have hs (i : ℤ) : HasSum (fun ℓ => e ℓ i) ((F - pulse (constantValue S) - u) i) :=
    ((hsum i).sub (modelImpulse_sum S i)).sub (mainLinear_sum S u i)
  intro k y
  rw [← (hasSum_test (u:=e) hs partition k y).tsum_eq]
  have hw := (S.level_summable k).mul_left (C/(S.N:ℝ)^30)
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hlevel k y) hw
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_le_tsum (hlevel k y) hw).trans
  rw [(S.level_summable k).tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (S.level_budget k) (by positivity)

private lemma total_small (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N →
      C/(S.N:ℝ)^30 * 2 + exteriorConstant/(S.N:ℝ)^100 + bandConstant*(60/(S.N:ℝ)^100) ≤
        3*(1/(S.N:ℝ)^20)/4 := by
  obtain ⟨N₀,hN⟩ := exists_nat_ge (4*(2*C+exteriorConstant+60*bandConstant))
  refine ⟨N₀,fun S hS => ?_⟩
  have hn := S.real_pos
  have hN' := hN.trans (Nat.cast_le.mpr hS)
  have h30 : 1 / (S.N:ℝ)^30 ≤ 1 / (S.N:ℝ)^21 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ S.N_one (by decide))
  have h100 : 1 / (S.N:ℝ)^100 ≤ 1 / (S.N:ℝ)^21 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ S.N_one (by decide))
  have hp := exteriorConstant_nonneg
  have hb := bandConstant_pos
  calc
    _ ≤ (2*C+exteriorConstant+60*bandConstant) * (1/(S.N:ℝ)^21) := by
      simp only [div_eq_mul_inv] at *
      linarith only [mul_le_mul_of_nonneg_left h30 hC,
        mul_le_mul_of_nonneg_left h100 hp,mul_le_mul_of_nonneg_left h100 hb.le]
    _ ≤ (3*(S.N:ℝ)/4) * (1/(S.N:ℝ)^21) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by
      rw [show (S.N:ℝ)^21 = (S.N:ℝ)^20 * S.N from pow_succ _ 20]
      field_simp

/-- The residual normalized sequence fits inside three quarters of
the trial ball for every sufficiently large dyadic scale. -/
theorem total_band_bound (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N →
      ∀ {s : S.Signs} {J : ℝ} {δ : S.Shift} {u : Seq} (realLevel : ℕ → Seq),
      S.DensityInputs J δ → S.Balanced s →
      (∀ k y ℓ, ‖test partition k (realLevel ℓ - modelImpulse S ℓ - mainLinear S u ℓ) y‖ ≤
        C/(S.N:ℝ)^30 * levelWeight S.n S.E k ℓ) →
      (∀ i, HasSum (fun ℓ => realLevel ℓ i)
        (normalized J S.U (envelope S.W S.v) (S.eta s J δ) i - outsideSum S s J δ i)) →
      BandBound partition (3*(1/(S.N:ℝ)^20)/4)
        (normalized J S.U (envelope S.W S.v) (S.eta s J δ) - u) := by
  obtain ⟨N₀,hN⟩ := total_small C hC
  refine ⟨N₀,?_⟩
  intro S hS s J δ u realLevel h hs hlevel hsum
  let F := normalized J S.U (envelope S.W S.v) (S.eta s J δ)
  let O := outsideSum S s J δ
  have h1 := level_error hC realLevel (F - O) u hlevel hsum
  have h2 : BandBound partition (exteriorConstant/(S.N:ℝ)^100)
      (O - pulse (exteriorValue S)) := outside_bands h hs
  have he : F - u = (F - O - pulse (constantValue S) - u) +
      (O - pulse (exteriorValue S)) + (pulse (constantValue S) + pulse (exteriorValue S)) := by
    abel
  change BandBound _ _ (F - u)
  rw [he]
  exact ((h1.add h2).add (zero_error S)).mono (hN S hS)

end SectionEight
