import AtomicSupport
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals on the frequency intervals

The variable v measures the displacement in the original frequency variable.
The central profile is φ(v) = Φ(σv). The side profile Ψ already includes its
amplitude and displacement by π/2. The interval sums are initially over all
of ℝ, using the profiles' zero extensions. Absolute convergence controls
both translation and interchange of the sums and integrals.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section

namespace AbsoluteMoment.Atomic

private lemma split_tsum_integrable (F : ℤ → ℝ → ℝ)
    (hi : ∀ q, Integrable (F q)) (hs : Summable (fun q => ∫ v, ‖F q v‖))
    (hp : ∀ t, Summable (fun q => F q t)) :
    Integrable (fun t => ∑' q, F q t) := by
  constructor
  · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℤ))
      (f := fun s t => ∑ i ∈ s, F i t)
    · intro s
      convert s.aestronglyMeasurable_sum (f := F) (fun i _ => (hi i).1) using 1
      ext
      simp
    · exact Eventually.of_forall (fun t => (hp t).hasSum)
  · have he (i : ℤ) : ∫⁻ a, ‖F i a‖ₑ = ‖∫ a, ‖F i a‖‖ₑ := by
      dsimp [enorm]
      rw [lintegral_coe_eq_integral _ (hi i).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
        Real.norm_of_nonneg (integral_nonneg fun a => abs_nonneg (F i a))]
      simp only [coe_nnnorm, Real.norm_eq_abs]
    rw [hasFiniteIntegral_iff_enorm]
    apply lt_of_le_of_lt (lintegral_mono (fun t => enorm_tsum_le_tsum_enorm))
    rw [lintegral_tsum (fun i => (hi i).1.enorm), funext he]
    exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2
      (NNReal.summable_coe.1 hs.abs))

private lemma bound_interval (F : ℝ → ℝ) (a M : ℝ) (ha : 0 ≤ a)
    (hm : AEStronglyMeasurable F volume) (hs : ∀ v, a < |v| → F v = 0)
    (hb : ∀ v, |v| ≤ a → |F v| ≤ M) :
    Integrable F ∧ (∫ v, ‖F v‖) ≤ 2*a*M := by
  let G : ℝ → ℝ := (Icc (-a) a).indicator (fun _ => M)
  have hi : Integrable G :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hle : ∀ v, ‖F v‖ ≤ G v := by
    intro v
    rw [Real.norm_eq_abs]
    by_cases h : |v| ≤ a
    · rw [show G v = M from indicator_of_mem (show v ∈ Icc (-a) a from abs_le.mp h) _]
      exact hb v h
    · rw [hs v (lt_of_not_ge h), abs_zero]
      simp [G, show v ∉ Icc (-a) a from fun hv => h (abs_le.mpr hv)]
  have hF : Integrable F := hi.mono' hm (Eventually.of_forall hle)
  refine ⟨hF, (integral_mono hF.norm hi hle).trans ?_⟩
  unfold G
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    max_eq_left (by linarith), smul_eq_mul]
  exact le_of_eq (by ring)

private lemma cell_grid (t : ℝ) :
    ∃ q : ℤ, ∃ v : ℝ, -π ≤ v ∧ v < π ∧ t = 2 * π * q + v := by
  let q := ⌊(t + π)/(2*π)⌋
  have h1 : (q:ℝ) ≤ (t + π)/(2*π) := Int.floor_le _
  have h2 : (t + π)/(2*π) < (q:ℝ)+1 := Int.lt_floor_add_one _
  have hpos : 0 < 2*π := by positivity
  rw [le_div_iff₀ hpos] at h1
  rw [div_lt_iff₀ hpos] at h2
  exact ⟨q, t-2*π*q, by linarith, by linarith, by ring⟩

private lemma far_cell {q j : ℤ} (h : j ≠ q) {v : ℝ} (hv : -π ≤ v) (hv' : v < π) :
    2 < |2*π*q + v - 2*π*j| := by
  rcases h.lt_or_gt with hj | hj
  · have hj1 : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ q)
    exact lt_of_lt_of_le (by nlinarith [Real.pi_gt_three]) (le_abs_self _)
  · have hj1 : (q : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ j)
    exact lt_of_lt_of_le (by nlinarith [Real.pi_gt_three]) (neg_le_abs _)

private lemma period_grid (F : ℤ → ℝ → ℝ) (f : ℝ → ℝ) (a : ℤ → ℝ)
    (ha : Summable a) (hm : ∀ q, Measurable (F q))
    (hs : ∀ q v, 2 < |v| → F q v = 0)
    (hb : ∀ q v, |F q v| ≤ a q)
    (he : ∀ q : ℤ, ∀ v : ℝ, -π ≤ v → v < π → f (2*π*q+v) = F q v) :
    Integrable f ∧ Integrable (fun v => ∑' q, F q v) ∧
      (∫ t, f t) = ∫ v, ∑' q, F q v := by
  have hi (q) := bound_interval (F q) 2 (a q) (by norm_num) (hm q).aestronglyMeasurable (hs q)
    (fun v _ => hb q v)
  have hS : Summable (fun q => ∫ v, ‖F q v‖) := by
    apply (ha.mul_left (2*2)).of_norm_bounded
    intro q
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hi q).2
  let H (q : ℤ) (t : ℝ) := F q (t - 2*π*q)
  have hiH (q : ℤ) : Integrable (H q) := (hi q).1.comp_sub_right _
  have hSH : Summable (fun q => ∫ t, ‖H q t‖) := by
    refine hS.congr (fun q => ?_)
    exact (integral_sub_right_eq_self (fun v => ‖F q v‖) (2*π*q)).symm
  have hfh : f = fun t => ∑' q, H q t := by
    funext t
    obtain ⟨q, v, hv, hv', rfl⟩ := cell_grid t
    rw [he _ _ hv hv', tsum_eq_single q]
    · simp [H]
    · exact fun j hj => hs j _ (far_cell hj hv hv')
  rw [hfh]
  refine ⟨split_tsum_integrable H hiH hSH (fun t => ha.of_norm_bounded fun q => ?_),
    split_tsum_integrable F (fun q => (hi q).1) hS
      (fun t => ha.of_norm_bounded fun q => ?_), ?_⟩
  · simpa only [Real.norm_eq_abs] using hb q (t - 2*π*q)
  · simpa only [Real.norm_eq_abs] using hb q t
  rw [← integral_tsum_of_summable_integral_norm hiH hSH,
      ← integral_tsum_of_summable_integral_norm (fun q => (hi q).1) hS]
  exact tsum_congr fun q => integral_sub_right_eq_self (F q) (2*π*q)


private lemma weight_bound {q : ℤ} (hq : q ≠ 0) {v : ℝ} (hv : |v| ≤ 2) :
    (q:ℝ)^2 ≤ (2*π*q+v)^2 := by
  have hq' : (1:ℝ) ≤ |(q:ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have h : |(q:ℝ)| ≤ |2*π*q+v| := by
    have hk := abs_sub_le (2*π*q+v) 0 v
    rw [sub_zero, zero_sub, abs_neg, add_sub_cancel_right, abs_mul, abs_of_pos
      (show 0 < 2*π by positivity)] at hk
    nlinarith [Real.pi_gt_three]
  nlinarith [sq_abs (q : ℝ), sq_abs (2*π*q+v),
    mul_self_le_mul_self (abs_nonneg _) h]

private def cell_bound (M : ℝ) (q : ℤ) := if q = 0 then M else M/(q:ℝ)^2

private lemma sum_cell_bound (M : ℝ) : Summable (cell_bound M) := by
  have h0 : Summable (fun q : ℤ => if q = 0 then M else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp; grind)
  refine (h0.add ((Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
    |>.mul_left M)).congr ?_
  intro q
  by_cases hq : q = 0 <;> simp [cell_bound, hq, div_eq_mul_inv]

private lemma cell_bound_nonneg {M : ℝ} (hM : 0 ≤ M) (q : ℤ) : 0 ≤ cell_bound M q := by
  unfold cell_bound
  split_ifs <;> positivity

private lemma bound_nonzero_cell {M y : ℝ} (hM : |y| ≤ M)
    {q : ℤ} (hq : q ≠ 0) {v : ℝ} (hv : |v| ≤ 2) :
    |y / (2*π*q+v)^2| ≤ cell_bound M q := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  rw [abs_div, abs_of_nonneg (sq_nonneg (2*π*q+v)), cell_bound, if_neg hq]
  exact (div_le_div_of_nonneg_right hM (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hM) (by positivity) (weight_bound hq hv))

/-- A single interval profile suffices for the positive side of each period.
The full-line identity follows from an absolutely convergent sum of translates. -/
theorem side_integral {n : ℕ} (hn : 0 < n) {σ r : ℝ}
    (Ψ : ℝ → ℂ) (z : ℤ → ℂ) (g : ℝ → ℂ)
    (hΨ : Continuous Ψ) (hsupp : ∀ v : ℝ, v < 1 ∨ 2 < v → Ψ v = 0)
    (hz : ∀ q, ‖z q‖ ≤ 1)
    (hg : ∀ q : ℤ, ∀ v : ℝ, -π ≤ v → v < π → g (2*π*q+v) = Ψ v * z q)
    (hside : (∫ v : ℝ, ∑' q : ℤ, ((Ψ v * z q)^n).re / (2*π*q+v)^2) = r / σ) :
    Integrable (side n g) ∧ (∫ t, side n g t) = r / σ := by
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (1:ℝ)) (b := 2)
      |>.exists_bound_of_continuousOn hΨ.continuousOn
  have hM0 := (norm_nonneg _).trans (hM 1 ⟨le_rfl, by norm_num⟩)
  let F (q : ℤ) (v : ℝ) := ((Ψ v * z q)^n).re / (2*π*q+v)^2
  have hm : ∀ q, Measurable (F q) := by
    intro q
    unfold F
    fun_prop
  have hzF (q : ℤ) (v : ℝ) (hv : v < 1 ∨ 2 < v) : F q v = 0 := by
    simp [F, hsupp _ hv, zero_pow hn.ne']
  have hs : ∀ q v, 2 < |v| → F q v = 0 := by
    intro q v hv
    apply hzF
    rcases lt_abs.mp hv with hp | hn <;> [right; left] <;> linarith
  have hb : ∀ q v, |F q v| ≤ cell_bound (M^n) q := by
    intro q v
    by_cases hv : v < 1 ∨ 2 < v
    · rw [hzF _ _ hv, abs_zero]
      exact cell_bound_nonneg (pow_nonneg hM0 _) q
    push Not at hv
    have hm' : |((Ψ v * z q)^n).re| ≤ M^n := by
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_pow, norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_of_le_one_right (norm_nonneg _) (hz q)).trans (hM _ hv)) _
    by_cases hq : q = 0
    · subst q
      unfold F
      rw [cell_bound, if_pos rfl, Int.cast_zero, mul_zero, zero_add, abs_div,
          abs_of_nonneg (sq_nonneg v)]
      apply (div_le_self (abs_nonneg _) _).trans hm'
      nlinarith [hv.1]
    · exact bound_nonzero_cell hm' hq (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩)
  have he : ∀ q : ℤ, ∀ v : ℝ, -π ≤ v → v < π → side n g (2*π*q+v) = F q v := by
    intro q v hv hv'
    rw [side, hg _ _ hv hv']
  obtain ⟨hi, _, hi'⟩ := period_grid F (side n g) _ (sum_cell_bound (M^n)) hm hs hb he
  exact ⟨hi, hi'.trans hside⟩

/-- The return sum over the nonzero periods, including the factor 1/(4π²). -/
def returnValue (z : ℤ → ℝ → ℂ) (n : ℕ) (v : ℝ) : ℝ :=
  ∑' q : ℤ, if q = 0 then 0 else ((z q v)^n).re / (2*π*q+v)^2

/-- Integral of the central defect in the paper's scaled variable. -/
def centralU (σ : ℝ) (φ : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ t, defect σ n (fun t => (φ t : ℂ)) t) / σ

/-- Integral of the central profile power in the paper's scaled variable. -/
def centralQ (σ : ℝ) (φ : ℝ → ℝ) (n : ℕ) : ℝ :=
  σ * ∫ t, (φ t)^n

/-- Remainder in the return contribution, before division by 4π²σ. -/
def returnError (σ : ℝ) (φ : ℝ → ℝ) (z : ℤ → ℝ → ℂ) (D : ℕ → ℝ) (n : ℕ) : ℝ :=
  4 * π^2 * σ * ∫ v, (φ v)^n * (returnValue z n v - D n / (4*π^2))

private lemma defect_on_grid {n : ℕ} (hn : 0 < n) (σ : ℝ) (φ : ℝ → ℝ)
    (z : ℤ → ℝ → ℂ) (f : ℝ → ℂ)
    (hφ : Continuous φ) (hφle : ∀ v, |φ v| ≤ 1)
    (hφzero : ∀ v, 1 < |v| → φ v = 0)
    (hzc : ∀ q, Continuous (z q)) (hz0 : ∀ v, z 0 v = 1)
    (hz : ∀ q v, ‖z q v‖ ≤ 1)
    (hf : ∀ q : ℤ, ∀ v : ℝ, -π ≤ v → v < π → f (2*π*q+v) = φ v * z q v) :
    Integrable (fun t => defect σ n f t - defect σ n (fun v => (φ v : ℂ)) t) ∧
    Integrable (fun v => φ v ^ n * returnValue z n v) ∧
    (∫ t, defect σ n f t - defect σ n (fun v => (φ v : ℂ)) t) =
      ∫ v, φ v ^ n * returnValue z n v := by
  let F (q : ℤ) (v : ℝ) : ℝ := φ v ^ n *
    (if q = 0 then 0 else ((z q v)^n).re / (2*π*q+v)^2)
  let b (t : ℝ) := defect σ n f t - defect σ n (fun v => (φ v : ℂ)) t
  have hm : ∀ q, Measurable (F q) := by
    intro q
    unfold F
    split_ifs
    · simp
    · have := hzc q
      fun_prop
  have hs (q : ℤ) (v : ℝ) (hv : 2 < |v|) : F q v = 0 := by
    simp [F, hφzero v (by linarith), zero_pow hn.ne']
  have hb : ∀ q v, |F q v| ≤ cell_bound 1 q := by
    intro q v
    by_cases hv : 2 < |v|
    · rw [hs q v hv, abs_zero]
      exact cell_bound_nonneg (by norm_num) q
    have hz' : |((z q v)^n).re| ≤ 1 := by
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz q v)
    unfold F
    rw [abs_mul, abs_pow]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hφle v))).trans ?_
    split_ifs with hq
    · rw [abs_zero]
      exact cell_bound_nonneg (by norm_num) q
    · exact bound_nonzero_cell hz' hq (le_of_not_gt hv)
  have he : ∀ q : ℤ, ∀ v : ℝ, -π ≤ v → v < π → b (2*π*q+v) = F q v := by
    intro q v hv hv'
    unfold F b defect
    rw [hf _ _ hv hv']
    by_cases hq : q = 0
    · subst q
      simp [hz0]
    · have hbig : 2 < |2*π*q+v| := by
        simpa using far_cell (j := 0) (Ne.symm hq) hv hv'
      simp only [if_neg hq, hφzero (2*π*q+v) (by linarith), Complex.ofReal_zero, zero_pow hn.ne',
        Complex.zero_re, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      ring
  have ha : (fun v => φ v ^ n * returnValue z n v) = (fun v => ∑' q, F q v) := by
    funext v
    unfold F returnValue
    rw [tsum_mul_left]
  rw [ha]
  exact period_grid F b _ (sum_cell_bound 1) hm hs hb he

/-- The interval split from a pointwise return estimate. The bound C can
be chosen independently of n. No absolute summability assumption on
the translates of the profile is needed. -/
theorem return_integral_split {n : ℕ} (hn : 0 < n)
    {σ W C₀ C : ℝ} (hσ : 1 ≤ σ) (hW0 : 0 ≤ W) (hW : W ≤ σ)
    (_hC₀ : 0 ≤ C₀) (hC : 2*C₀ ≤ C)
    (φ : ℝ → ℝ) (z : ℤ → ℝ → ℂ) (f : ℝ → ℂ) (D : ℕ → ℝ)
    (hφ : Continuous φ) (hφle : ∀ v, |φ v| ≤ 1)
    (hφzero : ∀ v, W / σ < |v| → φ v = 0)
    (hzc : ∀ q, Continuous (z q)) (hz0 : ∀ v, z 0 v = 1)
    (hz : ∀ q v, ‖z q v‖ ≤ 1)
    (hf : ∀ q : ℤ, ∀ v : ℝ, -π ≤ v → v < π → f (2*π*q+v) = φ v * z q v)
    (hi : Integrable (defect σ n (fun t => (φ t : ℂ))))
    (hret : ∀ v : ℝ, |v| ≤ W / σ →
      |returnValue z n v - D n / (4*π^2)| ≤ C₀ / σ^(125*n)) :
    Integrable (defect σ n f) ∧
    (∫ t, defect σ n f t) =
      σ * centralU σ φ n + (D n * centralQ σ φ n + returnError σ φ z D n) / (4*π^2*σ) ∧
    |returnError σ φ z D n| ≤ 4 * π^2 * C * W / σ^(125*n) := by
  have hσ0 : 0 < σ := by linarith
  have hr : W/σ ≤ 1 := (div_le_one hσ0).mpr hW
  have hr0 := div_nonneg hW0 hσ0.le
  have hpow (v : ℝ) : |φ v ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hφle v)
  have hip : Integrable (fun v => φ v ^ n) :=
    (bound_interval _ _ 1 hr0 (hφ.pow n).aestronglyMeasurable
      (fun v hv => by rw [hφzero v hv, zero_pow hn.ne']) (fun v _ => hpow v)).1
  obtain ⟨hb, ha, he⟩ := defect_on_grid hn σ φ z f hφ hφle
    (fun v hv => hφzero v (hr.trans_lt hv)) hzc hz0 hz hf
  have hi' : Integrable (defect σ n f) := by
    simpa only [Pi.add_def, sub_add_cancel] using hb.add hi
  let R (v : ℝ) := φ v^n * (returnValue z n v - D n / (4*π^2))
  have hR : R = fun v => φ v^n * returnValue z n v - φ v^n * (D n / (4*π^2)) := by
    funext v
    exact mul_sub _ _ _
  have hiR : Integrable R := by
    rw [hR]
    exact ha.sub (hip.mul_const _)
  refine ⟨hi', ?_, ?_⟩
  · have hE : returnError σ φ z D n = 4*π^2*σ * (∫ v, R v) := rfl
    rw [centralU, centralQ, hE, hR, integral_sub ha (hip.mul_const _), integral_mul_const]
    rw [integral_sub hi' hi] at he
    rw [← he]
    field_simp [Real.pi_ne_zero]
    ring
  · have hbound (v : ℝ) (hv : |v| ≤ W/σ) : |R v| ≤ C₀/σ^(125*n) := by
      unfold R
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hpow v)).trans (hret v hv)
    have hsupport (v : ℝ) (hv : W/σ < |v|) : R v = 0 := by
      simp [R, hφzero v hv, zero_pow hn.ne']
    have hnorm := (bound_interval R _ _ hr0 hiR.1 hsupport hbound).2
    have hnorm' := (norm_integral_le_integral_norm R).trans hnorm
    rw [Real.norm_eq_abs] at hnorm'
    change |4*π^2*σ * (∫ v, R v)| ≤ _
    rw [abs_mul, abs_of_pos (show 0 < 4*π^2*σ by positivity)]
    calc
      _ ≤ 4*π^2*σ * (2 * (W/σ) * (C₀/σ^(125*n))) :=
        mul_le_mul_of_nonneg_left hnorm' (by positivity)
      _ = 4*π^2 * (2*C₀) * W / σ^(125*n) := by field_simp
      _ ≤ _ := by gcongr

/-- Symmetric inverse-square weights at the displacement x of the manuscript.
The caller uses x = v/(2π). -/
def symWeight (q : ℤ) (x : ℝ) : ℝ :=
  (1 / ((q : ℝ) + x)^2 + 1 / ((q : ℝ) - x)^2) / 2

def symReturn (z : ℤ → ℝ → ℂ) (n : ℕ) (v : ℝ) : ℂ :=
  ∑' q : ℤ, if q = 0 then 0 else (z q v)^n * (symWeight q (v / (2*π)) : ℂ)

private lemma symWeight_formula (q : ℤ) (v : ℝ) :
    symWeight q (v / (2*π)) = (2 * π^2) *
      (1 / (2*π*q+v)^2 + 1 / (2*π*(-q:ℤ)+v)^2) := by
  have h : 2*π ≠ 0 := by positivity
  have h₁ : (q : ℝ) + v / (2*π) = (2*π*q + v) / (2*π) := by field_simp
  have h₂ : (q : ℝ) - v / (2*π) = - (2*π*(-q:ℤ) + v) / (2*π) := by
    push_cast
    field_simp
    ring
  rw [symWeight, h₁, h₂, div_pow, div_pow, neg_sq,
      div_div_eq_mul_div, div_div_eq_mul_div]
  ring

private def rawReturn (z : ℤ → ℝ → ℂ) (n : ℕ) (v : ℝ) (q : ℤ) : ℂ :=
  if q = 0 then 0 else (z q v)^n / (((2*π*q+v)^2 : ℝ):ℂ)

private lemma summable_raw (z : ℤ → ℝ → ℂ) (n : ℕ) (v : ℝ)
    (hv : |v| ≤ 2) (hz : ∀ q, ‖z q v‖ ≤ 1) : Summable (rawReturn z n v) := by
  apply (sum_cell_bound 1).of_norm_bounded
  intro q
  unfold rawReturn
  split_ifs with hq
  · rw [norm_zero]
    exact cell_bound_nonneg (by norm_num) q
  · have hM : |‖z q v ^ n‖| ≤ 1 := by
      rw [abs_of_nonneg (norm_nonneg _), norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz q)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (2*π*q+v))]
    have h := bound_nonzero_cell hM hq hv
    rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg _))] at h
    exact h

private lemma symReturn_term (z : ℤ → ℝ → ℂ) (n : ℕ) (v : ℝ)
    (hc : ∀ q, z (-q) v = conj (z q v)) (q : ℤ) :
    (if q = 0 then (0:ℂ) else (z q v)^n * (symWeight q (v / (2*π)) : ℂ)) =
      ((2*π^2 : ℝ):ℂ) * (rawReturn z n v q + conj (rawReturn z n v (-q))) := by
  by_cases hq : q = 0
  · subst q
    simp [rawReturn]
  rw [if_neg hq, rawReturn, if_neg hq, rawReturn, if_neg (neg_ne_zero.mpr hq),
    hc q, map_div₀, map_pow, starRingEnd_self_apply, Complex.conj_ofReal, symWeight_formula]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one]
  ring

/-- Pairing the signed integers is legitimate for every fixed v in the
return window. The resulting complex series is real, with the exact
factor 4π² relating it to the unsymmetrized real integral. -/
theorem symReturn_eq (z : ℤ → ℝ → ℂ) (n : ℕ) (v : ℝ)
    (hv : |v| ≤ 2) (hz : ∀ q, ‖z q v‖ ≤ 1)
    (hc : ∀ q, z (-q) v = conj (z q v)) :
    Summable (fun q : ℤ =>
      if q = 0 then (0:ℂ) else (z q v)^n * (symWeight q (v / (2*π)) : ℂ)) ∧
    symReturn z n v = ((4*π^2 * returnValue z n v : ℝ):ℂ) := by
  have hs := summable_raw z n v hv hz
  have hs' : Summable (fun q => conj (rawReturn z n v (-q))) :=
    (hs.comp_injective (Equiv.neg ℤ).injective).star
  constructor
  · exact ((hs.add hs').mul_left ((2*π^2 : ℝ):ℂ)).congr
      (fun q => (symReturn_term z n v hc q).symm)
  have he : (∑' q, rawReturn z n v q).re = returnValue z n v := by
    rw [Complex.re_tsum hs, returnValue]
    refine tsum_congr (fun q => ?_)
    unfold rawReturn
    split_ifs
    · rfl
    · exact Complex.div_ofReal_re _ _
  have hr : (∑' q : ℤ, rawReturn z n v (-q)) = ∑' q : ℤ, rawReturn z n v q :=
    (Equiv.neg ℤ).tsum_eq (rawReturn z n v)
  unfold symReturn
  simp_rw [symReturn_term z n v hc]
  rw [tsum_mul_left, hs.tsum_add hs', ← Complex.conj_tsum, hr, Complex.add_conj, he,
    ← Complex.ofReal_mul]
  congr 1
  ring

/-- The symmetrized estimate of the return lemma implies the pointwise
estimate used in the cell split with the same error constant. -/
theorem returnValue_of_symReturn {z : ℤ → ℝ → ℂ} {n : ℕ} {v D b : ℝ}
    (hv : |v| ≤ 2) (hz : ∀ q, ‖z q v‖ ≤ 1)
    (hc : ∀ q, z (-q) v = conj (z q v))
    (hs : ‖symReturn z n v - (D : ℂ)‖ ≤ b) :
    |returnValue z n v - D / (4*π^2)| ≤ b := by
  have h : 1 ≤ 4*π^2 := by nlinarith [Real.pi_gt_three]
  have hp : 0 < 4*π^2 := by linarith
  rw [(symReturn_eq z n v hv hz hc).2, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hs
  rw [← mul_div_cancel_left₀ (returnValue z n v) hp.ne', ← sub_div,
    abs_div, abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) h).trans hs

/-- Integral decomposition directly from the complex return equation
in symmetric inverse-square weights. -/
theorem return_integral_of_symReturn {n : ℕ} (hn : 0 < n)
    {σ W C₀ C : ℝ} (hσ : 1 ≤ σ) (hW0 : 0 ≤ W) (hW : W ≤ σ)
    (hC₀ : 0 ≤ C₀) (hC : 2*C₀ ≤ C)
    (φ : ℝ → ℝ) (z : ℤ → ℝ → ℂ) (f : ℝ → ℂ) (D : ℕ → ℝ)
    (hφ : Continuous φ) (hφle : ∀ v, |φ v| ≤ 1)
    (hφzero : ∀ v, W / σ < |v| → φ v = 0)
    (hzc : ∀ q, Continuous (z q)) (hz0 : ∀ v, z 0 v = 1)
    (hz : ∀ q v, ‖z q v‖ ≤ 1) (hc : ∀ q v, z (-q) v = conj (z q v))
    (hf : ∀ q : ℤ, ∀ v : ℝ, -π ≤ v → v < π → f (2*π*q+v) = φ v * z q v)
    (hi : Integrable (defect σ n (fun t => (φ t : ℂ))))
    (hret : ∀ v : ℝ, |v| ≤ W / σ → ‖symReturn z n v - (D n : ℂ)‖ ≤ C₀ / σ^(125*n)) :
    Integrable (defect σ n f) ∧
    (∫ t, defect σ n f t) =
      σ * centralU σ φ n + (D n * centralQ σ φ n + returnError σ φ z D n) / (4*π^2*σ) ∧
    |returnError σ φ z D n| ≤ 4 * π^2 * C * W / σ^(125*n) := by
  apply return_integral_split hn hσ hW0 hW hC₀ hC φ z f D hφ hφle hφzero hzc hz0 hz hf hi
  intro v hv
  have hr : W / σ ≤ 1 := (div_le_one (by linarith : 0 < σ)).mpr hW
  exact returnValue_of_symReturn (by linarith : |v| ≤ 2) (fun q => hz q v) (fun q => hc q v)
    (hret v hv)

#print axioms side_integral
#print axioms return_integral_split
#print axioms symReturn_eq
#print axioms returnValue_of_symReturn
#print axioms return_integral_of_symReturn

end AbsoluteMoment.Atomic

