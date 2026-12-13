import EnvelopeDerivatives

/-!
# Dominant levels of the sampling system

The cutoff error vanishes on a neighborhood of every point whose
level has appreciable mass. Elsewhere the square root of the peak is
at most N^(-105). This compensates for the N^5 derivative cost and
gives the N^(-100) error used in the two sampling estimates.
-/

open Set Filter Real
open SectionSeven
open SectionNine
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


def principalFactor := derivativeFactor * budgetFactor 4 0

def dominantFactor := 2 + principalFactor + 16 * principalFactor * (1 + bandConstant)

lemma principalFactor_pos : 0 < principalFactor :=
  mul_pos derivativeFactor_pos (budgetFactor_pos _ _)

lemma dominantFactor_two : 2 ≤ dominantFactor := by
  have hp := principalFactor_pos
  have hb := bandConstant_pos
  unfold dominantFactor
  nlinarith

lemma dominantFactor_positive : 0 < dominantFactor := by linarith [dominantFactor_two]

lemma dominantFactor_principal : principalFactor ≤ dominantFactor := by
  have hp := principalFactor_pos
  have hb := bandConstant_pos
  unfold dominantFactor
  nlinarith

lemma dominantFactor_cut : 16 * principalFactor * (1+bandConstant) ≤ dominantFactor := by
  unfold dominantFactor
  linarith [principalFactor_pos]

theorem P_principal (hS : S.Ready) (k ℓ : ℕ) (τ : Bool) :
    Symbol k (dominantFactor * (S.N:ℝ)^5 * S.E k ℓ) (P S.W S.v ℓ τ) := by
  refine ⟨S.P_smooth ℓ τ, fun ξ hξ => (S.P_scaled hS ℓ τ hξ).mono ?_⟩
  have hc := derivativeFactor_pos
  have he := S.E_pos k ℓ
  calc
    _ ≤ derivativeFactor * (S.N:ℝ)^5 * (budgetFactor 4 0 * S.E k ℓ) := by
      rw [mul_assoc (derivativeFactor * (S.N:ℝ)^5)]
      exact mul_le_mul_of_nonneg_left (S.peak_budget_linear hξ) (by positivity)
    _ = principalFactor * (S.N:ℝ)^5 * S.E k ℓ := by unfold principalFactor; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right dominantFactor_principal (by positivity)) he.le

lemma cutoff_gain {ℓ : ℕ} {ξ : ℝ} (hp : S.peak ℓ ξ ≤ 1 / (S.N:ℝ)^1900) :
    (S.N:ℝ)^5 * S.peak ℓ ξ ≤ (1 / (S.N:ℝ)^100) * Real.sqrt (S.peak ℓ ξ) := by
  have hn := S.real_pos
  have ht : Real.sqrt (S.peak ℓ ξ) ≤ 1 / (S.N:ℝ)^105 := by
    rw [Real.sqrt_le_iff,div_pow,one_pow,←pow_mul]
    exact ⟨by positivity,hp.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ S.N_one (by decide)))⟩
  have hh := mul_le_mul_of_nonneg_left ht (pow_pos hn 5).le
  have he : (S.N:ℝ)^5 * (1 / (S.N:ℝ)^105) = 1 / (S.N:ℝ)^100 := by
    rw [show (S.N:ℝ)^105 = (S.N:ℝ)^100 * (S.N:ℝ)^5 from pow_add _ 100 5]
    field_simp
  rw [he] at hh
  have h := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (S.peak ℓ ξ))
  rwa [mul_assoc,← sq,Real.sq_sqrt (S.peak_pos _ _).le] at h

private theorem P_cut (hS : S.Ready) (k ℓ : ℕ) (τ : Bool) (g : Profile)
    (hg : Symbol k (1+bandConstant) g)
    (hc : ∀ ξ, 1 / (S.N:ℝ)^1900 < S.peak ℓ ξ → g =ᶠ[𝓝 ξ] fun _ => 0) :
    Symbol k (dominantFactor / (S.N:ℝ)^100 * S.E k ℓ) (P S.W S.v ℓ τ * g) := by
  have hn := S.real_pos
  have he := S.E_pos k ℓ
  have hd := dominantFactor_positive
  have hc' := derivativeFactor_pos
  have hx := S.X_pos k ℓ
  have hb := bandConstant_pos
  refine ⟨(S.P_smooth ℓ τ).mul hg.smooth, fun ξ hξ => ?_⟩
  rcases lt_or_ge (1 / (S.N:ℝ)^1900) (S.peak ℓ ξ) with h|h
  · have hv : P S.W S.v ℓ τ * g =ᶠ[𝓝 ξ] fun _ => 0 := by
      filter_upwards [hc ξ h] with y hy
      rw [Pi.mul_apply,hy,mul_zero]
    exact (ScaledAt.vanish k hv).mono (by positivity)
  · apply ((S.P_scaled hS ℓ τ hξ).mul (hg.atPoint hξ) (S.P_smooth ℓ τ) hg.smooth).mono
    have h1 := mul_le_mul_of_nonneg_left (S.cutoff_gain h)
      (by positivity : 0 ≤ 16*derivativeFactor*(1+X S.n k ℓ)^4*(1+bandConstant))
    have h2 := mul_le_mul_of_nonneg_left (S.peak_budget_fixed (ℓ := ℓ) hξ)
      (by positivity : 0 ≤ 16*derivativeFactor*(1+bandConstant)*(1/(S.N:ℝ)^100))
    have h3 := mul_le_mul_of_nonneg_right dominantFactor_cut
      (by positivity : 0 ≤ (1/(S.N:ℝ)^100)*S.E k ℓ)
    unfold principalFactor at h3
    rw [show dominantFactor / (S.N:ℝ)^100 = dominantFactor * (1 / (S.N:ℝ)^100) by ring]
    linarith only [h1,h2,h3]

lemma local_level_one {ℓ : ℕ} {ξ : ℝ} (hp : 1 / (S.N:ℝ)^1900 < S.peak ℓ ξ) :
    (1-cutoff (levelCut S.n) ℓ) =ᶠ[𝓝 ξ] fun _ => 0 := by
  have hu : |ξ| < 3*(S.n ℓ:ℝ)/128 := lt_of_not_ge (fun h => hp.not_ge (S.peak_high h))
  have hl : ∀ᶠ y in 𝓝 ξ, ℓ = 0 ∨ 3*(S.n ℓ:ℝ)/512 ≤ |y| := by
    by_cases h : ℓ = 0
    · exact Eventually.of_forall (fun _ => Or.inl h)
    have h0 : 3*(S.n ℓ:ℝ)/512 < |ξ| := lt_of_not_ge (fun ht => hp.not_ge (S.peak_low h ht))
    exact ((continuous_abs.continuousAt.eventually (lt_mem_nhds h0))).mono
      (fun _ hy => Or.inr (le_of_lt hy))
  filter_upwards [hl,continuous_abs.continuousAt.eventually (gt_mem_nhds hu)] with y hy hy'
  rw [Pi.sub_apply,Pi.one_apply,cutoff,levelCut_one S.n S.n_pos hy (le_of_lt hy'),
    Complex.ofReal_one,sub_self]

lemma local_shift_zero {ℓ : ℕ} {ξ : ℝ} (hp : 1 / (S.N:ℝ)^1900 < S.peak ℓ ξ) :
    shiftCut S.n ℓ =ᶠ[𝓝 ξ] fun _ => 0 := by
  have hu : |ξ| < 3*(S.n ℓ:ℝ)/128 := lt_of_not_ge (fun h => hp.not_ge (S.peak_high h))
  have hu' : |ξ| < (S.n ℓ:ℝ)/2 := by linarith [S.n_one ℓ]
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hu')] with y hy
  exact shiftCut_zero S.n S.n_pos (le_of_lt hy)

theorem P_diagonal (hS : S.Ready) (k ℓ : ℕ) (τ : Bool) :
    Symbol k (dominantFactor / (S.N:ℝ)^100 * S.E k ℓ)
      (P S.W S.v ℓ τ * (1 - cutoff (levelCut S.n) ℓ)) := by
  apply S.P_cut hS
  · simpa only [norm_one] using
      (Symbol.const k 1).sub (levelCut_symbol S.n S.n_pos ℓ k)
  exact fun _ h => S.local_level_one h

theorem P_shifted (hS : S.Ready) (k ℓ : ℕ) (τ : Bool) :
    Symbol k (dominantFactor / (S.N:ℝ)^100 * S.E k ℓ)
      (P S.W S.v ℓ τ * shiftCut S.n ℓ) :=
  S.P_cut hS k ℓ τ _ ((shiftCut_symbol S.n S.n_pos ℓ k).mono (by linarith))
    (fun _ h => S.local_shift_zero h)

/-- All the normalized symbol and budget estimates of Section 7.2. -/
theorem dominant (hS : S.Ready) :
    Dominant S.n S.N S.W S.v S.E dominantFactor where
  positive := dominantFactor_positive.le
  nonneg k ℓ := (S.E_pos k ℓ).le
  summable := S.level_summable
  budget k := (S.level_budget k).trans dominantFactor_two
  cont := S.envelope_smooth.continuous
  even := S.envelope_even
  pos := S.envelope_pos
  sum := S.P_sum
  principal := S.P_principal hS
  diagonal := S.P_diagonal hS
  shifted := S.P_shifted hS

end SectionFive.Scale
