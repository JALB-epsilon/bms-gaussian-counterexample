import EnvelopeQuotient

/-!
# Four scaled derivatives of the normalized branches

The shifted denominator is estimated by summing the two shifted
branches of each level. The quotient bound then retains the individual
peak factor. The final constant is independent of the scale and band.
-/

open Set Filter Real
open SectionSeven
open SectionNine (dyad Window Profile Symbol ScaledAt)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


def denominatorFactor := 4 * slopeFactor * budgetFactor 4 0

def derivativeFactor := (17*denominatorFactor)^5 * 128^4

lemma denominatorFactor_ge : slopeFactor ≤ denominatorFactor := by
  have h := budgetFactor_six 4 (show (0:ℝ) ≤ 0 by rfl)
  unfold denominatorFactor
  nlinarith [slopeFactor_one]

lemma denominatorFactor_one : 1 ≤ denominatorFactor :=
  slopeFactor_one.trans denominatorFactor_ge

lemma derivativeFactor_pos : 0 < derivativeFactor := by
  have h := zero_lt_one.trans_le denominatorFactor_one
  unfold derivativeFactor
  positivity

private lemma slice_cost (hS : S.Ready) {k i : ℕ} (ℓ : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Window k) (hi : i ≤ 4) :
    dyad k ^ i * ‖S.slice (S.center ξ) i ℓ ξ‖ ≤
      (2 * slopeFactor * S.growth ^ i * budgetFactor 4 0 * S.series (S.center ξ) 0 ξ) *
        S.E k ℓ := by
  have hd := SectionNine.dyad_pos k
  have hg := S.growth_pos
  have hb := S.series_pos (S.center ξ) ξ
  have hf := slopeFactor_pos
  rw [slice,Real.norm_eq_abs,Fintype.sum_bool]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hd.le i)).trans
  rw [mul_add]
  apply (add_le_add (S.tilted_cost hS ℓ true hξ hi) (S.tilted_cost hS ℓ false hξ hi)).trans
  have he := mul_le_mul_of_nonneg_left (S.peak_budget_linear (ℓ := ℓ) hξ)
    (by positivity : 0 ≤ 2 * slopeFactor * S.growth ^ i * S.series (S.center ξ) 0 ξ)
  linarith only [he]

theorem centered_denominator (hS : S.Ready) {k : ℕ} {ξ : ℝ} (hξ : ξ ∈ Window k)
    (i : ℕ) (hi : i ≤ 4) :
    dyad k ^ i * |iteratedDeriv i (S.series (S.center ξ) 0) ξ| ≤
      denominatorFactor * S.growth ^ i * S.series (S.center ξ) 0 ξ := by
  let F := 2 * slopeFactor * S.growth ^ i * budgetFactor 4 0 * S.series (S.center ξ) 0 ξ
  have hf : 0 ≤ F := by
    have := slopeFactor_pos
    have := S.growth_pos
    have := budgetFactor_pos 4 0
    have := S.series_pos (S.center ξ) ξ
    unfold F
    positivity
  have hs := (S.slice_summable (S.center ξ) i ξ).norm
  rw [S.series_iterated,series,←Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs)
    (pow_nonneg (SectionNine.dyad_pos k).le i)).trans
  rw [←hs.tsum_mul_left]
  apply ((hs.mul_left _).tsum_le_tsum (fun ℓ => S.slice_cost hS ℓ hξ hi)
    ((S.E_summable k).mul_left F)).trans
  rw [(S.E_summable k).tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (S.E_budget k) hf).trans_eq
    (by unfold F denominatorFactor; ring)

lemma fraction_smooth (ℓ : ℕ) (τ : Bool) : ContDiff ℝ ∞ (S.fraction ℓ τ) := by
  have h : S.tilted 0 ℓ τ = branch S.W S.v ℓ τ := funext (S.tilted_zero ℓ τ)
  exact (h ▸ S.tilted_smooth 0 ℓ τ : ContDiff ℝ ∞ (branch S.W S.v ℓ τ)).div
    S.envelope_smooth (fun ξ => (S.envelope_pos ξ).ne')

theorem P_smooth (ℓ : ℕ) (τ : Bool) : ContDiff ℝ 4 (P S.W S.v ℓ τ) :=
  Complex.ofRealCLM.contDiff.comp
    (contDiff_infty.mp (S.fraction_smooth ℓ τ) 4)

lemma P_iterated (ℓ : ℕ) (τ : Bool) (i : ℕ) :
    iteratedDeriv i (P S.W S.v ℓ τ) =
      fun ξ => ((iteratedDeriv i (S.fraction ℓ τ) ξ : ℝ) : ℂ) := by
  induction i with
  | zero => rw [iteratedDeriv_zero,iteratedDeriv_zero]; rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    simp only [iteratedDeriv_succ]
    have hd := ((contDiff_infty.mp (S.fraction_smooth ℓ τ)) (i+1)).differentiable_iteratedDeriv' i
    exact funext fun ξ => (hd ξ).hasDerivAt.ofReal_comp.deriv

lemma fraction_deriv (hS : S.Ready) {k : ℕ} (ℓ : ℕ) (τ : Bool)
    {ξ : ℝ} (hξ : ξ ∈ Window k) (i : ℕ) (hi : i ≤ 4) :
    dyad k ^ i * |iteratedDeriv i (S.fraction ℓ τ) ξ| ≤
      (17*denominatorFactor)^(i+1) * S.growth^i * ((1+X S.n k ℓ)^4 * S.peak ℓ ξ) := by
  have hp := S.peak_pos ℓ ξ
  have hx := S.X_pos k ℓ
  have hb := S.series_pos (S.center ξ) ξ
  have hg := S.growth_pos
  refine quotient_bound (SectionNine.dyad_pos k).le denominatorFactor_one hg.le
    (by positivity) (contDiff_infty.mp (S.fraction_smooth ℓ τ) 4)
    (contDiff_infty.mp (S.series_smooth (S.center ξ)) 4) hb
    (S.centered_denominator hS hξ) ?_ i hi
  intro j hj
  have he : S.fraction ℓ τ * S.series (S.center ξ) 0 = S.tilted (S.center ξ) ℓ τ :=
    funext (S.fraction_tilted (S.center ξ) ℓ τ)
  rw [he,S.tilted_iterated]
  apply (S.tilted_cost hS ℓ τ hξ hj).trans
  gcongr
  exact denominatorFactor_ge

/-- Equation (7.6). The peak is retained for the later site estimates. -/
theorem P_scaled (hS : S.Ready) {k : ℕ} (ℓ : ℕ) (τ : Bool)
    {ξ : ℝ} (hξ : ξ ∈ Window k) :
    ScaledAt k (derivativeFactor * (S.N:ℝ)^5 * (1+X S.n k ℓ)^4 * S.peak ℓ ξ)
      (P S.W S.v ℓ τ) ξ := by
  intro i hi
  rw [S.P_iterated,Complex.norm_real,Real.norm_eq_abs]
  apply (S.fraction_deriv hS ℓ τ hξ i hi).trans
  have hp := S.peak_pos ℓ ξ
  have hx := S.X_pos k ℓ
  have hQ : 1 ≤ 17*denominatorFactor := by linarith [denominatorFactor_one]
  have hQ' : 0 ≤ 17*denominatorFactor := by linarith
  have hg := S.growth_pos
  have he := mul_le_mul (pow_le_pow_right₀ hQ (show i+1 ≤ 5 by omega))
    ((pow_le_pow_right₀ S.growth_one hi).trans S.growth_power)
    (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_right he
    (show 0 ≤ (1+X S.n k ℓ)^4 * S.peak ℓ ξ by positivity)).trans_eq
      (by unfold derivativeFactor; ring)

end SectionFive.Scale
