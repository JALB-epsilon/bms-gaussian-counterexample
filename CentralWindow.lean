import CentralLower
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Uniformity in the scale parameter

The parameter box for the smooth factors is fixed before choosing σ.
Both normalized arguments tend to zero. Also exp(-T/8) / κ tends to
zero, so the Gaussian truncation error is negligible in the tail.
-/

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate ContDiff
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open Construction ReturnBridge


variable {j : ℕ} {σ cD b d e : ℝ}

private lemma eventual_log_small (r C : ℝ) {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ σ : ℝ in atTop, C * ((Real.log σ)^r / σ^m) ≤ ε := by
  have ht := (isLittleO_log_rpow_rpow_atTop r (Nat.cast_pos.mpr hm)).tendsto_div_nhds_zero
  have ht' := ht.const_mul C
  simp only [mul_zero,Real.rpow_natCast] at ht'
  exact ht'.eventually (ge_mem_nhds he)

/-- The Gaussian cutoff error is smaller than any fixed multiple of κ at
sufficiently large scales. -/
lemma eventual_cutoff_small (j : ℕ) (hcD : 0 < cD) (he : 0 < e) :
    ∀ᶠ σ : ℝ in atTop, Real.exp (-height σ/8) ≤ e * kappa j cD σ := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventual_log_small (order j) (4*π^2*(1000:ℝ)^order j/cD)
      (show 0 < (6:ℕ) by decide) he] with σ hs hh
  have hσ := zero_lt_one.trans hs
  have hL := Real.log_pos hs
  have hk := kappa_positive j hcD hs
  have hex : Real.exp (-height σ/8) = (σ^8)⁻¹ := by
    rw [height,show -(64*Real.log σ)/8 = -(((8:ℕ):ℝ)*Real.log σ) by push_cast; ring,
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log hσ]
  rw [← div_le_iff₀ hk,hex]
  refine le_trans (le_of_eq ?_) hh
  rw [kappa,amplitude,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1000) hL.le]
  field_simp

lemma eventual_kappa_small (j : ℕ) (hcD : 0 < cD) (hd : 0 < d) :
    ∀ᶠ σ in atTop, kappa j cD σ ≤ d := by
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)), eventual_log_small 0 (32*cD/π^2)
      (show 0 < (1:ℕ) by decide) hd] with σ hs hl hh
  have ht : 1 ≤ 2*height σ := by unfold height; linarith
  have hp : 0 ≤ order j + 1 := by linarith [order_pos j]
  have h := le_mul_of_one_le_right (kappa_positive j hcD hs).le (Real.one_le_rpow ht hp)
  refine (h.trans (kappa_upper j hcD hs)).trans ?_
  simpa only [Real.rpow_zero,pow_one,mul_one_div] using hh

/-- Parameter pair used by the fixed compact family. -/
def arguments (j : ℕ) (cD σ : ℝ) :=
  params (power j) (scale (order j) (kappa j cD σ)) (width (height σ))

lemma arguments_fst (j : ℕ) (cD : ℝ) (hs : 1 < σ) :
    (arguments j cD σ).1 = kappa j cD σ * (2*height σ)^(order j+1) := by
  have ht : 0 < height σ := by have := Real.log_pos hs; unfold height; positivity
  have he := scaled_argument (power_eq j) (kappa j cD σ) (width (height σ))
  rw [abs_of_pos (width_pos ht), width_sq ht, show 4*height σ/2 = 2*height σ by ring] at he
  exact he.symm

lemma arguments_snd (j : ℕ) (cD : ℝ) (hs : 1 < σ) :
    (arguments j cD σ).2 = (arguments j cD σ).1 * (2*height σ) := by
  have ht : 0 < height σ := by have := Real.log_pos hs; unfold height; positivity
  simp only [arguments,params,pow_add,width_sq ht]
  ring

/-- The normalized arguments enter every fixed admissible parameter
box. -/
theorem eventual_arguments (j : ℕ) (hcD : 0 < cD) (hb : 0 < b) :
    ∀ᶠ σ in atTop, arguments j cD σ ∈ box b := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventual_log_small 0 (32*cD/π^2) (show 0 < (1:ℕ) by decide) hb,
    eventual_log_small 1 ((32*cD/π^2)*128) (show 0 < (1:ℕ) by decide) zero_lt_one]
    with σ hs h1 h2
  have ht : 0 < height σ := by have := Real.log_pos hs; unfold height; positivity
  have hk := kappa_positive j hcD hs
  have hpos : 0 < (arguments j cD σ).1 := by
    rw [arguments_fst _ _ hs]
    positivity
  have hu : (arguments j cD σ).1 ≤ (32*cD/π^2)/σ := by
    rw [arguments_fst _ _ hs]
    exact kappa_upper j hcD hs
  refine ⟨⟨hpos.le,hu.trans ?_⟩,?_⟩
  · simpa only [Real.rpow_zero,pow_one,mul_one_div] using h1
  · change 0 ≤ (arguments j cD σ).2 ∧ (arguments j cD σ).2 ≤ 1
    rw [arguments_snd _ _ hs]
    refine ⟨by positivity,(mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*height σ)).trans ?_⟩
    refine le_trans (le_of_eq ?_) h2
    rw [Real.rpow_one,pow_one,height]
    ring

/-- Fixed positive proportionality factor. The outer cusp coefficient
in the exact decomposition is κ times this number. -/
def coupling (j : ℕ) := (1:ℝ)/(2*2^(order j+1))

lemma coupling_pos (j : ℕ) : 0 < coupling j := by unfold coupling; positivity

lemma scale_coupling (j : ℕ) (κ : ℝ) : scale (order j) κ/2 = κ * coupling j := by
  unfold scale coupling
  ring

def factor (j : ℕ) (D : ℝ → ℝ) (cD σ : ℝ) :=
  stretch (shape (power j) D (arguments j cD σ)) (width (height σ))

/-- A fixed bound on the derivatives of the correction factor works
for every sufficiently large σ. -/
theorem factor_uniform {D : ℝ → ℝ} {R : ℝ} (h : Branch (order j) (power j) D R)
    (hcD : 0 < cD) (N : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ σ in atTop,
      Localized N (window σ) E (factor j D cD σ) := by
  obtain ⟨b,E,hb,hE,he⟩ := h.shape_uniform N
  refine ⟨E,hE,?_⟩
  filter_upwards [eventual_data h hcD,eventual_arguments j hcD hb] with σ hσ ha
  have ht := hσ.1.Tpos
  have hw : 1 ≤ width (height σ) := by nlinarith [width_pos ht,width_sq ht,hσ.1.large]
  rw [← height_window]
  exact he _ ha _ hw

end AbsoluteMoment.Atomic.Central

