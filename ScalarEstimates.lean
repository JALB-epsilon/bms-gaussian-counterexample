import ThreeEstimates

/-!
# Simultaneous choice of a sufficiently large scale

The constants from the three profiles are fixed before σ. The relative
errors on every coset fit a single budget. The estimate on the inner
region below uses the weaker lower bound c/σ, which already suffices.
-/

noncomputable section
namespace AbsoluteMoment.Atomic.Construction

open ReturnBridge Filter Real
open scoped Topology

lemma eventual_amplitude (D s : ℝ) :
    ∀ᶠ σ : ℝ in atTop, D * (amplitude σ)^s ≤ σ := by
  have hh := ((isLittleO_log_rpow_rpow_atTop s one_pos).const_mul_left
    (D * (1000 : ℝ)^s)).eventuallyLE
  filter_upwards [eventually_ge_atTop (1:ℝ), hh] with σ hσ hg
  have hlog := Real.log_nonneg hσ
  rw [amplitude, Real.mul_rpow (by norm_num) hlog, ← mul_assoc]
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hσ)] at hg
  exact (le_abs_self _).trans hg

lemma eventual_radius {r : ℕ} {s : ℝ} (hs : s < (r:ℝ)/2) (D : ℝ) :
    ∀ᶠ σ : ℝ in atTop, D * (amplitude σ)^s ≤ (1+√(Real.log σ))^r := by
  have hh := ((tendsto_rpow_atTop (sub_pos.mpr hs)).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (D * (1000:ℝ)^s))
  filter_upwards [eventually_gt_atTop (1:ℝ), hh] with σ hσ hg
  have hlog := Real.log_pos hσ
  simp only [Function.comp_apply, Real.rpow_sub hlog] at hg
  rw [amplitude, Real.mul_rpow (by norm_num) hlog.le, ← mul_assoc]
  refine le_trans ((le_div_iff₀ (Real.rpow_pos_of_pos hlog _)).mp hg) ?_
  rw [show (r:ℝ)/2 = (1:ℝ)/2 * (r:ℝ) by ring, Real.rpow_mul_natCast hlog.le,
    ← Real.sqrt_eq_rpow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _

lemma eventual_window : ∀ᶠ σ : ℝ in atTop, window σ < σ := by
  filter_upwards [eventually_gt_atTop (0:ℝ), window_small.eventually
    (gt_mem_nhds one_pos)] with σ hσ hw
  exact (div_lt_one hσ).mp hw

lemma amplitude_one {σ : ℝ} (hlog : 1 ≤ Real.log σ) : 1 ≤ amplitude σ := by
  unfold amplitude
  linarith

lemma kappa_pos {j : ℕ} {cD σ : ℝ} (hσ : 1 < σ) (hD : 0 < cD) :
    0 < kappa j cD σ := by
  have hA : 0 < amplitude σ := mul_pos (by norm_num) (Real.log_pos hσ)
  have hs : 0 < σ := by linarith
  unfold kappa
  positivity

lemma kappa_small {j : ℕ} {cD σ : ℝ} (hσ : 1 ≤ σ) (hA : 1 ≤ amplitude σ)
    (hD : cD ≤ σ) : kappa j cD σ ≤ 1 := by
  have hσ0 : 0 < σ := by linarith
  have hA0 : 0 < amplitude σ := by linarith
  have hp : 1 ≤ 4*π^2 := by nlinarith [Real.pi_gt_three]
  apply (div_le_one (by positivity : 0 < 4*π^2*σ^2*amplitude σ ^ order j)).mpr
  exact hD.trans ((le_self_pow₀ hσ (by decide : 2 ≠ 0)).trans
    ((le_mul_of_one_le_left (sq_nonneg _) hp).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hA (order_pos j).le))))

lemma small_pos (j : ℕ) {σ : ℝ} (hσ : 1 < σ) : 0 < small j σ := by
  have hA : 0 < amplitude σ := mul_pos (by norm_num) (Real.log_pos hσ)
  have hs : 0 < σ := by linarith
  unfold small
  positivity

lemma delta_le_small (j : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) (hA : 1 ≤ amplitude σ) :
    delta σ ≤ small j σ := by
  have hs : 0 < σ := by linarith
  have hu := Real.one_le_rpow hA (exponent_pos j).le
  unfold delta small
  apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < σ^2)
    (pow_le_pow_right₀ hσ (by decide : 2 ≤ 4))).trans
  exact div_le_div_of_nonneg_right hu (by positivity)

lemma compact_exp {σ y : ℝ} (hσ : 1 ≤ σ) (hy : rad y ≤ 1+√(Real.log σ)) :
    1 / σ ≤ Real.exp (-y^2/2) := by
  have hb : |y| ≤ √(Real.log σ) := le_of_add_le_add_left hy
  have he := mul_self_le_mul_self (abs_nonneg y) hb
  rw [← sq, ← sq, sq_abs, Real.sq_sqrt (Real.log_nonneg hσ)] at he
  rw [one_div, ← Real.exp_log (show 0 < σ by linarith), ← Real.exp_neg, Real.exp_le_exp]
  linarith [sq_nonneg y]

/-- These scalar inequalities do not involve the profiles selected at σ. -/
structure Fits (j : ℕ) (cD c K σ : ℝ) : Prop where
  large : 4 ≤ σ
  wide : 1 ≤ amplitude σ
  narrow : window σ < σ
  ksmall : kappa j cD σ ≤ 1
  inner : 4*K * small j σ ≤ c / σ
  outer : 4*K * small j σ ≤ c * kappa j cD σ * (1 + √(Real.log σ))^(extra j)

theorem eventually_fits (j : ℕ) {cD c : ℝ} (hcD : 0 < cD) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ σ : ℝ in atTop, Fits j cD c K σ := by
  filter_upwards [eventually_ge_atTop (4:ℝ), eventually_ge_atTop cD,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)), eventual_window,
    eventual_amplitude (4*K/c) (exponent j),
    eventual_radius (extra_large j) (4*K * (4*π^2) / (c*cD))]
    with σ hσ hD hlog hw hnear hfar
  have hσ1 : 1 ≤ σ := by linarith
  have hs : 0 < σ := by linarith
  have ha := amplitude_one hlog
  have hA : 0 < amplitude σ := by linarith
  refine ⟨hσ, ha, hw, kappa_small hσ1 ha hD, ?_, ?_⟩
  · unfold small
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hnear
    field_simp
    linarith
  · rw [Real.rpow_add hA, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hfar
    unfold small kappa
    field_simp
    nlinarith only [hfar]

end AbsoluteMoment.Atomic.Construction

