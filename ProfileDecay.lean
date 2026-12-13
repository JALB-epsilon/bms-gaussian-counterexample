import ScalarEstimates

/-!
# Inverse transforms sampled on the five-adic cosets

This module substitutes the estimates for the three profiles into the
exact mass formula. No lower bound uniform in the residue probabilities
is used. The factor ν₀(u)/σ remains outside the positive bracket.
-/

noncomputable section
namespace AbsoluteMoment.Atomic.Construction

open ReturnBridge MeasureTheory
open scoped Real

variable {j : ℕ} {cD c K σ C C₀ C₁ C₂ : ℝ}
  {Φ : ℝ → ℝ} {ν : ℝ → FiveResidue → ℝ} {M : FiveResidue → ℝ → ℝ}
  {G : ℝ → ℂ} {z : ℤ → ℂ} {r : ℕ → ℝ}

lemma Fits.big (h : Fits j cD c K σ) : 1 < σ := by linarith [h.large]
lemma Fits.pos (h : Fits j cD c K σ) : 0 < σ := by linarith [h.large]

def Fits.budget (h : Fits j cD c K σ) (hD : 0 < cD)
    (hc : 0 < c) (hK : 0 < K) (hC : 0 < C) : Budget (m j) (extra j) where
  T := 1 + √(Real.log σ)
  c := c * kappa j cD σ
  g := c / σ
  M := C * (1 + kappa j cD σ)
  A := K * small j σ
  D := K * small j σ * kappa j cD σ
  mlarge := by unfold m; omega
  Tlarge := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  cpos := mul_pos hc (kappa_pos h.big hD)
  Mpos := mul_pos hC (by linarith [kappa_pos (j:=j) h.big hD])
  Anonneg := (mul_pos hK (small_pos j h.big)).le
  Dnonneg := (mul_pos (mul_pos hK (small_pos j h.big)) (kappa_pos h.big hD)).le
  near := by
    have h₁ := mul_le_of_le_one_right (mul_pos hK (small_pos j h.big)).le h.ksmall
    linarith [h.inner]
  fast := by linarith only [h.outer]
  slow := by
    have h₁ := h.inner.trans (div_le_self hc.le h.big.le)
    linarith only [mul_le_mul_of_nonneg_right h₁ (kappa_pos (j:=j) h.big hD).le]

lemma rad_sample (hσ : 0 < σ) (x : Site) :
    rad (loc fiveRep x / σ) = radius σ x := by
  rw [rad, radius, abs_div, abs_of_pos hσ]

lemma CentralEstimates.upper' (hΦ : CentralEstimates j cD c C σ Φ) (hC : 0 < C)
    (y : ℝ) : (inverseRow (fun w => (Φ w : ℂ)) y).re ≤
      C * (1+kappa j cD σ) / rad y ^ m j := by
  have hr : 1 ≤ rad y := le_add_of_nonneg_right (abs_nonneg _)
  have hu : 1 / rad y ^ smooth j ≤ 1 / rad y ^ m j :=
    div_le_div_of_nonneg_left zero_le_one
      (pow_pos (by linarith : 0 < rad y) _)
      (pow_le_pow_right₀ hr (Nat.le_add_right _ _))
  refine (Complex.re_le_norm _).trans ((hΦ.upper y).trans ?_)
  rw [mul_div_assoc, add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hu _) hC.le

lemma profile_error (h : Fits j cD c (C₁*C+2*C₂) σ)
    (hD : 0 < cD) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hΦ : CentralEstimates j cD c C σ Φ)
    (hν : ReturnEstimates j cD C₀ C₁ σ ν M)
    (hG : SideEstimates (smooth j) C₂ σ z r G) (x : Site) :
    |residueBracket σ (scaledCentral σ Φ) ν x| +
      |sideBracket σ (scaledSide σ (delta σ) G) x| ≤
      (C₁*C + 2*C₂) * small j σ / radius σ x ^ smooth j +
      (C₁*C + 2*C₂) * small j σ * kappa j cD σ / radius σ x ^ (m j + 2) := by
  let y := loc fiveRep x / σ
  have hs := small_pos j h.big
  have hd : 0 < delta σ := by have := h.pos; unfold delta; positivity
  have hk := kappa_pos (j:=j) h.big hD
  have h1 := (residueBracket_norm h.pos M hΦ.support hν.ratio x).trans
    (mul_le_mul_of_nonneg_left (hΦ.multiplier C₁ hC₁ _ (hν.regular x.1) y) (abs_nonneg _))
  have h2 := (sideBracket_norm h.pos (delta σ) G x).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left
      (show |delta σ| ≤ small j σ by rw [abs_of_pos hd]; exact delta_le_small j h.big.le h.wide)
      (by norm_num : (0:ℝ) ≤ 2)) (hG.decay y) (norm_nonneg _) (by positivity))
  rw [abs_of_pos hs] at h1
  refine (add_le_add h1 h2).trans ?_
  rw [← rad_sample h.pos]
  have hr : 0 < rad y := by unfold rad; positivity
  have hn : 0 ≤ 2*C₂ * small j σ * kappa j cD σ / rad y ^ (m j + 2) := by positivity
  dsimp [y] at *
  simp only [div_eq_mul_inv] at hn ⊢
  linarith only [hn]

theorem sampled_decay (h : Fits j cD c (C₁*C+2*C₂) σ)
    (hD : 0 < cD) (hc : 0 < c) (hC : 0 < C) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hΦ : CentralEstimates j cD c C σ Φ)
    (hν : ReturnEstimates j cD C₀ C₁ σ ν M)
    (hG : SideEstimates (smooth j) C₂ σ z r G) :
    Decay σ (h.budget hD hc (by positivity) hC) (centralBracket σ (scaledCentral σ Φ))
      (residueBracket σ (scaledCentral σ Φ) ν) (sideBracket σ (scaledSide σ (delta σ) G)) := by
  have hk := kappa_pos (j:=j) h.big hD
  constructor
  · intro x hx
    rw [centralBracket_scale h.pos]
    have he := compact_exp h.big.le (y:=loc fiveRep x/σ) (by rw [rad_sample h.pos]; exact hx)
    have hn : 0 < rad (loc fiveRep x / σ) := by unfold rad; positivity
    change c / σ ≤ _
    refine le_trans ?_ (hΦ.lower _)
    rw [← mul_one_div c]
    exact mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_right (by positivity))) hc.le
  · intro x
    rw [centralBracket_scale h.pos, ← rad_sample h.pos]
    change c * kappa j cD σ / _ ≤ _
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le)
      hc.le).trans (hΦ.lower _)
  · intro x
    rw [centralBracket_scale h.pos, ← rad_sample h.pos]
    exact hΦ.upper' hC _
  · exact profile_error h hD hC₁ hC₂ hΦ hν hG

end AbsoluteMoment.Atomic.Construction

