import CentralWindow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Lemma 2.2. Central cancellation and inverse Fourier bounds

This file supplies the central estimate of the construction for every
j ≥ 1 and every positive return constant cD. All three Fourier bounds
use the same profile as the simultaneous frequency-space estimates.
-/

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate ContDiff
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open Construction ReturnBridge

variable {j : ℕ} {R cD σ : ℝ} {D : ℝ → ℝ}

private lemma base_width (h : Data (order j) (power j) D R
    (kappa j cD σ) (height σ)) : 1 ≤ width (height σ) := by
  nlinarith [h.large,width_pos h.Tpos,width_sq h.Tpos]

private lemma center_shape (h : Data (order j) (power j) D R
    (kappa j cD σ) (height σ)) (x : ℝ) :
    center j D cD σ x = terms 0 (stretch cutoff (width (height σ))) x -
      kappa j cD σ * coupling j * terms (alpha j) (factor j D cD σ) |x| := by
  have he := h.decomposition x
  rw [scale_coupling] at he
  exact he

private lemma mod_shape_plus (h : Data (order j) (power j) D R
    (kappa j cD σ) (height σ)) (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    f x * x^2 * center j D cD σ x =
      terms 2 (f * stretch cutoff (width (height σ))) x -
      kappa j cD σ * coupling j * terms (alpha j+2) (f * factor j D cD σ) x := by
  rw [center_shape h,abs_of_nonneg hx]
  simp only [terms,Pi.mul_apply,pow_add]
  ring

private lemma mod_shape_minus (h : Data (order j) (power j) D R
    (kappa j cD σ) (height σ)) (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    f (-x) * (-x)^2 * center j D cD σ (-x) =
      terms 2 (f * stretch cutoff (width (height σ))) (-x) -
      kappa j cD σ * coupling j * terms (alpha j+2)
        ((fun w => f (-w)) * factor j D cD σ) x := by
  rw [center_shape h,abs_neg,abs_of_nonneg hx]
  simp only [terms,Pi.mul_apply,pow_add]
  ring

/-- All estimates of Lemma 2.2 on the fixed analytic branch D.
The constants are independent of σ, the observation n and the multiplier. -/
theorem branch_estimates (h : Branch (order j) (power j) D R) (hcD : 0 < cD) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ σ in atTop,
      CentralEstimates j cD c C σ (center j D cD σ) := by
  obtain ⟨A,hA,hbase⟩ := cutoff_uniform (smooth j)
  obtain ⟨E,hE,hfactor⟩ := factor_uniform h hcD (smooth j)
  have ht := coupling_pos j
  have hL : 0 < 2*moments (order j) 0 := mul_pos zero_lt_two (moments_pos h.Jge _)
  have hm : m j < smooth j := by unfold smooth extra; omega
  have hα : alpha j < smooth j := by unfold smooth m extra alpha; omega
  have h2 : alpha j+2 < smooth j := by unfold smooth m extra alpha; omega
  obtain ⟨c,d,e,hc,hd,he,hlo⟩ := inverse_lower hm hE hL ht
  obtain ⟨P,hP,hup⟩ := inverse_upper 0 hα hA hE ht
  obtain ⟨Q,hQ,hmul⟩ := inverse_upper 2 h2
    (show 0 < 2^smooth j * A by positivity) (show 0 < 2^smooth j * E by positivity) ht
  refine ⟨c,max P Q,hc,hP.trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventual_data h hcD,eventual_core h hcD,hfactor,
    eventual_kappa_small j hcD hd,eventual_cutoff_small j hcD he]
    with σ hσ hcore hg hκ hcut
  have H := hσ.1
  have hb : Localized (smooth j) (window σ) A (stretch cutoff (width (height σ))) := by
    rw [← height_window]
    exact hbase _ (base_width H)
  have hg0 : factor j D cD σ 0 = 2*moments (order j) 0 := by
    rw [factor,stretch,zero_div,shape_origin h H.ppos]
  refine ⟨hcore.continuous,hcore.origin,hcore.even,hcore.unit,hcore.support,
    hcore.germ,hcore.equation,?_,?_,?_⟩
  · intro y
    rw [← gaussian_real]
    exact hlo _ _ H.pos H.large hκ hcut _ _ hg.toRegular hg0 (center_shape H) y
  · intro y
    have hr := rad_pos y
    have hk := H.pos
    have h0 := hup 1 _ zero_lt_one hk _ _ _ (center j D cD σ)
      (by rw [one_mul]; exact hb.toRegular)
      (by rw [one_mul]; exact hg.toRegular)
      (by rw [one_mul]; exact hg.toRegular)
      (fun x hx => by rw [center_shape H, abs_of_nonneg hx])
      (fun x hx => by rw [center_shape H, abs_neg, abs_of_nonneg hx]) y
    rw [one_mul, show alpha j + 1 = m j from rfl] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro C₁ hC₁ f hf y
    have hr := rad_pos y
    have hk := H.pos
    have h1 := hmul C₁ _ hC₁ hk _ _ _ (fun x => f x * x^2 * center j D cD σ x)
      (hb.multiply hC₁ hf) (hg.multiply hC₁ hf) (hg.multiply_reflect hC₁ hf)
      (mod_shape_plus H f) (mod_shape_minus H f) y
    rw [show alpha j + 2 + 1 = m j+2 by unfold alpha m; omega] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hC₁.le) (by positivity))

/-- Lemma 2.2, with exactly the shared statement of the assembly theorem. -/
theorem central_lemma (hj : 1 ≤ j) : CentralLemma j := by
  obtain ⟨D,R,h,_⟩ := central_equation hj
  intro cD hcD
  obtain ⟨c,C,hc,hC,he⟩ := branch_estimates h hcD
  exact ⟨c,C,hc,hC,he.mono fun _ hσ => ⟨_,hσ⟩⟩

#print axioms central_lemma

end AbsoluteMoment.Atomic.Central
