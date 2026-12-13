import ThreeEstimates
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

/-! # Uniform analytic bounds on the real return window -/
open Set Real Complex Filter MeasureTheory Metric
open AbsoluteMoment.Atomic.Construction ReturnBridge
open scoped Topology ComplexConjugate
noncomputable section
namespace AnalyticWindow

def region (W : ℝ) : Set ℂ := ball (0:ℂ) (W+2)

lemma region_open (W : ℝ) : IsOpen (region W) := isOpen_ball

lemma region_mem {W w : ℝ} (hw : |w| ≤ W) : (w:ℂ) ∈ region W := by
  rw [region, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  linarith

lemma region_ball {W w : ℝ} (hw : |w| ≤ W) : closedBall (w:ℂ) 1 ⊆ region W := by
  intro z hz
  rw [mem_closedBall] at hz
  rw [region, mem_ball]
  have h := dist_triangle z (w:ℂ) 0
  rw [dist_zero_right (w:ℂ), Complex.norm_real, Real.norm_eq_abs] at h
  linarith

def restrictRe (f : ℂ → ℂ) (x : ℝ) := (f x).re

lemma real_iterated {S : Set ℂ} (hS : IsOpen S) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f S)
    (n : ℕ) {x : ℝ} (hx : (x:ℂ) ∈ S) :
    iteratedDeriv n (restrictRe f) x = (iteratedDeriv n f x).re := by
  induction n generalizing f with
  | zero => simp [restrictRe]
  | succ n ih =>
    have he : deriv (restrictRe f) =ᶠ[𝓝 x] restrictRe (deriv f) := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hS.mem_nhds hx)]
        with y hy
      exact (hf.differentiableAt (hS.mem_nhds hy)).hasDerivAt.real_of_complex.deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', he.iteratedDeriv_eq n, ih (hf.deriv hS)]

theorem multiplier_of_disk {W C : ℝ} (hW : 0 < W) (hC : 0 ≤ C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (region W)) (hb : ∀ z ∈ region W, ‖f z‖ ≤ C) (B : ℕ) :
    Multiplier B W (B.factorial*C) (restrictRe f) := by
  have hc (k : ℕ) (x : ℝ) (hx : x ∈ Icc (-W) W) :
      ContDiffAt ℝ k (restrictRe f) x :=
    (hf.analyticAt ((region_open W).mem_nhds (region_mem (abs_le.mpr hx)))).contDiffAt.real_of_complex
  refine ⟨fun x hx => (hc B x hx).contDiffWithinAt, ?_⟩
  intro k hk x hx
  have hx' := abs_le.mpr hx
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith)) (hc k x hx) hx,
    real_iterated (region_open W) hf k (region_mem hx')]
  have hu := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k zero_lt_one
    (hf.mono (closure_ball_subset_closedBall.trans (region_ball hx'))).diffContOnCl
    (fun z hz => hb z (region_ball hx' (sphere_subset_closedBall hz)))
  rw [one_pow, div_one] at hu
  exact (Complex.abs_re_le_norm _).trans (hu.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.factorial_le hk) hC))

def budget (j : ℕ) (σ : ℝ) := small j σ * (window σ + 2)^2

theorem amplitude_decay (r : ℝ) :
    Tendsto (fun σ => amplitude σ ^ r / σ^2) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop r (by norm_num : (0:ℝ)<2)).tendsto_div_nhds_zero
    ).const_mul ((1000:ℝ)^r)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with σ hσ
  dsimp only [amplitude]
  rw [Real.mul_rpow (by norm_num) (Real.log_nonneg hσ), Real.rpow_two, mul_div_assoc]

theorem budget_small (j : ℕ) : Tendsto (budget j) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (amplitude_decay (exponent j + 1))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with σ hσ
    have hl := Real.log_nonneg hσ
    unfold budget small amplitude
    positivity
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1:ℝ)] with σ hl hσ
  change 1 ≤ Real.log σ at hl
  have ha : 0 < amplitude σ := by unfold amplitude; linarith
  have hw : (window σ + 2)^2 ≤ amplitude σ := by
    unfold window amplitude
    nlinarith [Real.sq_sqrt (show 0 ≤ Real.log σ by linarith),
      sq_nonneg (√(Real.log σ) - 1)]
  rw [budget, small, Real.rpow_add ha, Real.rpow_one, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (sq_nonneg _)

/-! ## Displacement from a scaled complex frequency -/

def argAt (σ : ℝ) (w : ℂ) : ℂ := w / σ / ↑(2*π:ℝ)

def stepAt (σ : ℝ) (w : ℂ) : ℂ := -(amplitude σ : ℂ) * argAt σ w ^ 2

lemma argAt_real (σ w : ℝ) : argAt σ w = (↑(w/σ/(2*π) : ℝ) : ℂ) := by
  rw [argAt, Complex.ofReal_div, Complex.ofReal_div]

lemma argAt_diff (σ : ℝ) : Differentiable ℂ (argAt σ) := by
  unfold argAt
  fun_prop

lemma stepAt_diff (σ : ℝ) : Differentiable ℂ (stepAt σ) := by
  unfold stepAt argAt
  fun_prop

lemma argAt_neg (σ : ℝ) (w : ℂ) : argAt σ (-w) = -argAt σ w := by
  rw [argAt, argAt, neg_div, neg_div]

lemma stepAt_neg (σ : ℝ) (w : ℂ) : stepAt σ (-w) = stepAt σ w := by
  rw [stepAt, argAt_neg, neg_sq, stepAt]

lemma stepAt_real (σ w : ℝ) : conj (stepAt σ w) = stepAt σ w := by
  rw [stepAt, argAt_real, map_mul, map_neg, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]

lemma amplitude_le_power (j : ℕ) {σ : ℝ} (ha : 1 ≤ amplitude σ) :
    amplitude σ ≤ amplitude σ ^ exponent j := by
  nth_rw 1 [← Real.rpow_one (amplitude σ)]
  exact Real.rpow_le_rpow_of_exponent_le ha (by unfold exponent; linarith [order_pos j])

lemma argAt_bound (j : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) (ha : 1 ≤ amplitude σ)
    (w : ℂ) (hw : w ∈ region (window σ)) :
    amplitude σ * ‖argAt σ w‖^2 ≤ budget j σ := by
  have hσ' := zero_lt_one.trans_le hσ
  have ha' := zero_lt_one.trans_le ha
  rw [region, mem_ball, dist_zero_right] at hw
  have hz : ‖argAt σ w‖ ≤ (window σ + 2) / σ := by
    rw [argAt, norm_div, norm_div, Complex.norm_of_nonneg hσ'.le,
      Complex.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2 * π)]
    exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
      (div_le_div_of_nonneg_right hw.le hσ'.le)
  rw [budget, small, div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  exact mul_le_mul (amplitude_le_power j ha) (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (sq_nonneg _) (by positivity)

structure Safe (j : ℕ) (r K C σ : ℝ) : Prop where
  large : 1 ≤ σ
  amp : 1 ≤ amplitude σ
  wide : 0 < window σ
  disk : ∀ w ∈ region (window σ), argAt σ w ∈ ball (0:ℂ) r
  step : ∀ w ∈ region (window σ), ‖stepAt σ w‖ * K ≤ 1/2
  positive : ∀ w : ℝ, |w| ≤ window σ → small j σ * w^2 * C ≤ 1/2

theorem eventually_safe (j : ℕ) {r K C : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∀ᶠ σ : ℝ in atTop, Safe j r K C σ := by
  have hk : Tendsto (fun σ => budget j σ * K) atTop (𝓝 0) := by
    simpa using (budget_small j).mul_const K
  have hc : Tendsto (fun σ => budget j σ * C) atTop (𝓝 0) := by
    simpa using (budget_small j).mul_const C
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (budget_small j).eventually (gt_mem_nhds (by positivity : (0:ℝ) < r^2)),
    hk.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hc.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with σ hσ hl hb hk' hc'
  change 1 ≤ Real.log σ at hl
  have ha : 1 ≤ amplitude σ := by unfold amplitude; linarith
  have hw : 0 < window σ := by
    have hl' := zero_lt_one.trans_le hl
    unfold window
    positivity
  refine ⟨hσ,ha,hw,?_,?_,?_⟩
  · intro w hw'
    have h := (le_mul_of_one_le_left (sq_nonneg _) ha).trans (argAt_bound j hσ ha w hw')
    rw [mem_ball, dist_zero_right]
    nlinarith
  · intro w hw'
    rw [stepAt, norm_mul, norm_neg, Complex.norm_of_nonneg (zero_le_one.trans ha), norm_pow]
    exact (mul_le_mul_of_nonneg_right (argAt_bound j hσ ha w hw') hK).trans hk'
  intro w hw'
  have hsmall : 0 ≤ small j σ := by
    have ha' := zero_lt_one.trans_le ha
    unfold small
    positivity
  have h' := abs_le.mp hw'
  have h2 : w^2 ≤ (window σ + 2)^2 := by nlinarith [h'.1,h'.2]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hsmall) hC).trans hc'

/-- Even extension to all displacements, holding the two endpoint values fixed. -/
def clip (σ v : ℝ) : ℝ := max (-(window σ)) (min (σ*v) (window σ))

lemma clip_continuous (σ : ℝ) : Continuous (clip σ) := by unfold clip; fun_prop

lemma clip_abs {σ : ℝ} (hW : 0 < window σ) (v : ℝ) : |clip σ v| ≤ window σ :=
  abs_le.mpr ⟨le_max_left .., max_le (by linarith) (min_le_right ..)⟩

lemma clip_neg {σ : ℝ} (hW : 0 < window σ) (v : ℝ) : clip σ (-v) = -clip σ v := by
  unfold clip
  rw [mul_neg]
  rcases le_total (σ*v) (-(window σ)) with h|h
  · rw [min_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_left (by linarith), max_eq_left h, neg_neg]
  rcases le_total (σ*v) (window σ) with h'|h'
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left h', max_eq_right h]
  rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_right h',
    max_eq_right (by linarith)]

lemma clip_div {σ w : ℝ} (hσ : 0 < σ) (hw : |w| ≤ window σ) : clip σ (w/σ) = w := by
  rw [clip, mul_div_cancel₀ _ hσ.ne', min_eq_left (abs_le.mp hw).2,
    max_eq_right (abs_le.mp hw).1]

lemma clip_window {σ v : ℝ} (hσ : 0 < σ) (hv : |v| ≤ window σ / σ) : clip σ v = σ*v := by
  have hh : |σ*v| ≤ window σ := by
    rw [abs_mul, abs_of_pos hσ, mul_comm]
    exact (le_div_iff₀ hσ).mp hv
  rw [clip, min_eq_left (abs_le.mp hh).2, max_eq_right (abs_le.mp hh).1]

#print axioms multiplier_of_disk
#print axioms budget_small
#print axioms eventually_safe
#print axioms clip_neg
end AnalyticWindow
