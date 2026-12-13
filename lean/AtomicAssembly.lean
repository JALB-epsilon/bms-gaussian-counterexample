import ExactObservations
import Mathlib.Analysis.Fourier.AddCircle

/-!
# The final implication for the atomic construction

This file proves the Fourier formula for iid sums, the correction
identity, and the inversion of the coset rows in Section 2. It also
proves the rescaling to the original units and the return to one at
large frequencies. The later modules construct the actual rows.
-/

namespace AbsoluteMoment.Atomic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ComplexConjugate
noncomputable section

private def cosineKernel (x t : ℝ) := (1 - Real.cos (t * x)) / t ^ 2

private theorem cosineKernel_nonneg (x t : ℝ) : 0 ≤ cosineKernel x t :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)

private theorem integrable_cosineKernel (x : ℝ) : Integrable (cosineKernel x) := by
  apply (integrable_inv_one_add_sq.const_mul (2 + x ^ 2 / 2)).mono' (by
    apply Measurable.aestronglyMeasurable
    unfold cosineKernel
    fun_prop)
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (cosineKernel_nonneg _ _)]
  by_cases ht : t = 0
  · subst t
    simp [cosineKernel]
    positivity
  change (1 - Real.cos (t * x)) / t ^ 2 ≤ (2 + x ^ 2 / 2) / (1 + t ^ 2)
  apply (div_le_div_iff₀ (sq_pos_of_ne_zero ht) (by positivity)).mpr
  have localBound := Real.one_sub_sq_div_two_le_cos (x := t * x)
  have globalBound := mul_le_mul_of_nonneg_right
    (show 1 - Real.cos (t * x) ≤ 2 by linarith [Real.neg_one_le_cos (t * x)]) (sq_nonneg t)
  nlinarith only [localBound, globalBound]

private theorem cosineKernel_scaling (x : ℝ) :
    ∫ t, cosineKernel x t = |x| * ∫ t, cosineKernel 1 t := by
  by_cases hx : x = 0
  · simp [hx, cosineKernel]
  have h (t : ℝ) : cosineKernel x t = x ^ 2 * cosineKernel 1 (x * t) := by
    simp only [cosineKernel, mul_one, mul_comm t x, mul_pow]
    by_cases ht : t = 0
    · simp [ht]
    field_simp
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, abs_inv, ← sq_abs x]
  field_simp [abs_ne_zero.mpr hx]

private theorem integral_exp_cos (t : ℝ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.cos (t * x)) = (1 + t ^ 2)⁻¹ := by
  let a : ℂ := -1 + t * Complex.I
  have ha : a.re < 0 := by simp [a]
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  have h (x : ℝ) : (Complex.exp (a * x)).re = Real.exp (-x) * Real.cos (t * x) := by
    rw [Complex.exp_re]
    simp [a, Complex.mul_re, Complex.mul_im]
  simp_rw [← h]
  have hre := integral_re hi
  change (∫ x : ℝ in Ioi 0, (Complex.exp (a * x)).re) =
    (∫ x : ℝ in Ioi 0, Complex.exp (a * x)).re at hre
  rw [hre, integral_exp_mul_complex_Ioi ha]
  simp [a, Complex.div_re, Complex.normSq_apply, sq, mul_comm]

/-- Calibrate ∫(1 − cos t)/t² using the unit exponential density and Fubini. -/
private theorem integral_cosineKernel_one : ∫ t, cosineKernel 1 t = Real.pi := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F (x t : ℝ) := Real.exp (-x) * cosineKernel x t
  let C := ∫ t, cosineKernel 1 t
  have hmoment : (∫ x in Ioi (0 : ℝ), x * Real.exp (-x)) = 1 := by
    simpa [Real.Gamma_add_one (one_ne_zero : (1 : ℝ) ≠ 0)] using
      integral_rpow_mul_exp_neg_rpow (p := 1) (q := 1) (by norm_num) (by norm_num)
  have hiMoment : Integrable (fun x : ℝ => x * Real.exp (-x)) ν := by
    simpa [ν, IntegrableOn] using
      integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 1) (by norm_num) (by norm_num)
  have hFi (x : ℝ) : Integrable (F x) := (integrable_cosineKernel x).const_mul _
  have hFx (x : ℝ) : ∫ t, F x t = Real.exp (-x) * (|x| * C) := by
    dsimp only [F]
    rw [integral_const_mul, cosineKernel_scaling]
  have hpos : ∀ᵐ x ∂ν, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hF : Integrable (Function.uncurry F) (ν.prod volume) := by
    apply (integrable_prod_iff (by
      apply Measurable.aestronglyMeasurable
      dsimp [Function.uncurry, F, cosineKernel]
      fun_prop)).mpr
    refine ⟨ae_of_all _ hFi, (hiMoment.mul_const C).congr ?_⟩
    filter_upwards [hpos] with x hx
    change x * Real.exp (-x) * C = ∫ t, ‖F x t‖
    have hn (t : ℝ) : ‖F x t‖ = F x t :=
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (cosineKernel_nonneg _ _))
    simp_rw [hn, hFx, abs_of_pos hx]
    ring
  have hleft : (∫ x, ∫ t, F x t ∂volume ∂ν) = C := by
    have h := (integral_congr_ae (μ := ν) (f := fun x => ∫ t, F x t)
      (g := fun x => (x * Real.exp (-x)) * C) (by
        filter_upwards [hpos] with x hx
        rw [hFx, abs_of_pos hx]
        ring))
    rwa [integral_mul_const, show (∫ x, x * Real.exp (-x) ∂ν) = 1 from hmoment, one_mul] at h
  have hright (t : ℝ) (ht : t ≠ 0) : (∫ x, F x t ∂ν) = (1 + t ^ 2)⁻¹ := by
    have he := integrableOn_exp_neg_Ioi (0 : ℝ)
    have hc : Integrable (fun x : ℝ => Real.exp (-x) * Real.cos (t * x)) ν := by
      apply he.mono' (by fun_prop)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have heq (x : ℝ) : F x t = (Real.exp (-x) - Real.exp (-x) * Real.cos (t * x)) / t ^ 2 := by
      dsimp [F, cosineKernel]; ring
    simp_rw [heq]
    rw [integral_div, integral_sub he hc]
    change ((∫ x in Ioi (0 : ℝ), Real.exp (-x)) -
      (∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.cos (t * x))) / t ^ 2 = _
    rw [integral_exp_neg_Ioi_zero, integral_exp_cos]
    field_simp [show 1 + t ^ 2 ≠ 0 by positivity]
    ring
  change C = _
  rw [← hleft, integral_integral_swap hF]
  calc
    _ = ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_congr_ae <|
      (volume.ae_ne (0 : ℝ)).mono fun t ht => hright t ht
    _ = Real.pi := integral_univ_inv_one_add_sq

/-- Fubini for the nonnegative absolute-moment kernel at an integrable random variable. -/
private theorem absoluteMoment_kernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hm : Measurable X) (hi : Integrable X μ) :
    let f := fun t : ℝ => (1 - ∫ x, Real.cos (t * X x) ∂μ) / t ^ 2
    Integrable f ∧ (∫ t, f t) = Real.pi * ∫ x, |X x| ∂μ := by
  let F (x : Ω) (t : ℝ) := cosineKernel (X x) t
  have hx (x : Ω) : ∫ t, F x t = |X x| * Real.pi :=
    (cosineKernel_scaling _).trans (by rw [integral_cosineKernel_one])
  have hF : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff (by
      apply Measurable.aestronglyMeasurable
      dsimp [Function.uncurry, F, cosineKernel]
      fun_prop)).mpr
    refine ⟨ae_of_all _ (fun x => integrable_cosineKernel (X x)), (hi.abs.mul_const Real.pi).congr ?_⟩
    filter_upwards with x
    change |X x| * Real.pi = ∫ t, ‖F x t‖
    simpa only [Real.norm_eq_abs, abs_of_nonneg (cosineKernel_nonneg _ _), F] using (hx x).symm
  have ht (t : ℝ) : (∫ x, F x t ∂μ) = (1 - ∫ x, Real.cos (t * X x) ∂μ) / t ^ 2 := by
    have hcos : Integrable (fun x => Real.cos (t * X x)) μ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ => Real.abs_cos_le_one _)
    dsimp only [F, cosineKernel]
    rw [integral_div, integral_sub (integrable_const _) hcos]
    simp
  constructor
  · exact hF.integral_prod_right.congr (ae_of_all _ ht)
  · simp_rw [← ht]
    rw [← integral_integral_swap hF]
    simp_rw [hx, integral_mul_const, mul_comm _ Real.pi]


/-- On a product of iid copies the cosine expectation is the real power moment. -/
private theorem cos_expectation (μ : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    (∫ x : Fin n → ℝ, Real.cos (t * ∑ i, x i) ∂(Prefix.iidProduct μ n)) =
    ((charFun (μ : Measure ℝ) t) ^ n).re := by
  let X (i : Fin n) (x : Fin n → ℝ) := x i
  have hX : iIndepFun X (Measure.pi fun _ : Fin n => (μ : Measure ℝ)) :=
    iIndepFun_pi (X := fun _ : Fin n => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
  have h := congrFun (hX.charFun_map_sum_eq_prod
    (fun i => (measurable_pi_apply i).aemeasurable)) t
  have eval (i : Fin n) :=
    (measurePreserving_eval (fun _ : Fin n => (μ : Measure ℝ)) i).map_eq
  let F (x : Fin n → ℝ) := ∑ i, x i
  let ν : Measure (Fin n → ℝ) := Prefix.iidProduct μ n
  have hm : Measurable F := by unfold F; fun_prop
  have hc : charFun (ν.map F) t = charFun (μ : Measure ℝ) t ^ n := by
    simpa [ν, F, X, Prefix.iidProduct, Finset.sum_fn, eval] using h
  let g (x : Fin n → ℝ) := Complex.exp ((↑(t * F x) : ℂ) * Complex.I)
  have hi : Integrable g ν := by
    refine Integrable.of_bound (by unfold g; fun_prop) 1 (ae_of_all _ fun x => ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have he : (∫ x, g x ∂ν) = charFun (ν.map F) t := by
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    simp [g]
  have hr := integral_re hi
  change (∫ x, (g x).re ∂ν) = (∫ x, g x ∂ν).re at hr
  rw [he, hc] at hr
  simpa only [g, Complex.exp_ofReal_mul_I_re, ν, F] using hr

theorem iid_fourier (μ : ProbabilityMeasure ℝ) (hi : Integrable id (μ : Measure ℝ)) (n : ℕ) :
    let f := fun t : ℝ => (1 - ((charFun (μ : Measure ℝ) t) ^ n).re) / t ^ 2
    Integrable f ∧ (∫ t, f t) = Real.pi * Prefix.absSumMoment μ n := by
  have h : Integrable (fun x : Fin n → ℝ => ∑ i, x i) (Prefix.iidProduct μ n) :=
    integrable_finset_sum _ fun i _ =>
      (measurePreserving_eval (fun _ : Fin n => (μ : Measure ℝ)) i).integrable_comp_of_integrable hi
  have ob := absoluteMoment_kernel (by fun_prop) h
  dsimp only at ob
  simp_rw [cos_expectation] at ob
  exact ob

/-- Calibrate the full-line Gaussian term by integrating a Gaussian in its scale. -/
theorem gaussian_kernel {c : ℝ} (hc : 0 < c) :
    let f := fun t : ℝ => (1 - Real.exp (-(c*t)^2)) / t^2
    Integrable f ∧ (∫ t, f t) = 2 * Real.sqrt Real.pi * c := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 c)
  let F (s t : ℝ) := 2 * s * Real.exp (-(s*t)^2)
  have hpos : ∀ᵐ s ∂ν, 0 < s :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hs => hs.1)
  have h1 (s : ℝ) (hs : 0 < s) :
      Integrable (F s) ∧ (∫ t, F s t) = 2 * Real.sqrt Real.pi := by
    have he : F s = fun t : ℝ => (2*s) * Real.exp (-(s^2) * t^2) := by
      funext t; simp [F, mul_pow]
    rw [he, integral_const_mul, integral_gaussian, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_sq hs.le]
    constructor
    · exact (integrable_exp_neg_mul_sq (sq_pos_of_pos hs)).const_mul _
    · field_simp
  have hF : Integrable (Function.uncurry F) (ν.prod volume) := by
    apply (integrable_prod_iff (by
      apply Measurable.aestronglyMeasurable
      dsimp [Function.uncurry, F]
      fun_prop)).mpr
    have hconst : Integrable (fun _ : ℝ => 2 * Real.sqrt Real.pi) ν :=
      integrableOn_const (by simp [Real.volume_Ioc])
    refine ⟨hpos.mono (fun s hs => (h1 s hs).1), hconst.congr ?_⟩
    filter_upwards [hpos] with s hs
    change 2 * Real.sqrt Real.pi = ∫ t, ‖F s t‖
    have hnorm (t : ℝ) : ‖F s t‖ = F s t := Real.norm_of_nonneg (by unfold F; positivity)
    simp_rw [hnorm, (h1 s hs).2]
  have hright (t : ℝ) (ht : t ≠ 0) :
      (∫ s, F s t ∂ν) = (1 - Real.exp (-(c*t)^2))/t^2 := by
    let G (s : ℝ) := -Real.exp (-(s*t)^2) / t^2
    have hd (s : ℝ) (_ : s ∈ uIcc 0 c) : HasDerivAt G (F s t) s := by
      have aux := (((((hasDerivAt_id' s).mul_const t).pow 2).neg.exp).neg).div_const (t^2)
      convert aux using 1
      dsimp [F]
      field_simp
    have hi : IntervalIntegrable (fun s => F s t) volume 0 c :=
      (show Continuous (fun s => F s t) by unfold F; fun_prop).intervalIntegrable _ _
    change (∫ s in Ioc (0:ℝ) c, F s t) = _
    rw [← intervalIntegral.integral_of_le hc.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp [G]
    ring
  have hleft : (∫ s, ∫ t, F s t ∂volume ∂ν) = 2 * Real.sqrt Real.pi * c := by
    calc
      _ = ∫ _s, 2 * Real.sqrt Real.pi ∂ν :=
        integral_congr_ae (hpos.mono (fun s hs => (h1 s hs).2))
      _ = _ := by
        simp only [ν, setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hc.le,
          smul_eq_mul]
        ring
  have he := (volume.ae_ne (0:ℝ)).mono (fun t ht => hright t ht)
  constructor
  · exact hF.integral_prod_right.congr he
  · rw [← integral_congr_ae he, ← integral_integral_swap hF]
    exact hleft


/-- Full power series integrands in the unscaled frequency variable of Section 2. -/
def defect (σ : ℝ) (n : ℕ) (f : ℝ → ℂ) (t : ℝ) :=
  ((f t ^ n).re - Real.exp (-(n : ℝ) * σ^2 * t^2 / 2)) / t^2

def side (n : ℕ) (g : ℝ → ℂ) (t : ℝ) := (g t ^ n).re / t^2

def glue (f g : ℝ → ℂ) (t : ℝ) := f t + g t + conj (g (-t))

def Separated (f g : ℝ → ℂ) : Prop :=
  ∀ t, (f t = 0 ∨ g t = 0) ∧ (f t = 0 ∨ g (-t) = 0) ∧ (g t = 0 ∨ g (-t) = 0)

theorem disjoint_powers {f g : ℝ → ℂ} (h : Separated f g) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    glue f g t ^ n = f t ^ n + g t ^ n + conj (g (-t) ^ n) := by
  rcases h t with ⟨h1,h2,h3⟩
  rcases h1 with hf|hg
  · rcases h3 with hg|hg
    · simp [glue, hf, hg, zero_pow hn.ne']
    · simp [glue, hf, hg, zero_pow hn.ne']
  · rcases h2 with hf|hf
    · simp [glue, hf, hg, zero_pow hn.ne']
    · simp [glue, hf, hg, zero_pow hn.ne']

/-- Test the signs and the factor two from the two reflected side intervals. -/
theorem cancel {σ : ℝ} (hσ : 0 < σ) {f g : ℝ → ℂ} (h : Separated f g)
    {n : ℕ} (hn : 0 < n) (hf : Integrable (defect σ n f)) (hg : Integrable (side n g))
    {r : ℝ} (hr : r = -σ * (∫ t, defect σ n f t) / 2)
    (hside : (∫ t, side n g t) = r / σ) :
    Integrable (defect σ n (glue f g)) ∧ (∫ t, defect σ n (glue f g) t) = 0 := by
  have heq : defect σ n (glue f g) = fun t =>
      defect σ n f t + side n g t + side n g (-t) := by
    funext t
    dsimp only [defect, side]
    rw [disjoint_powers h hn, Complex.add_re, Complex.add_re, Complex.conj_re]
    ring
  rw [heq]
  refine ⟨(hf.add hg).add hg.comp_neg, ?_⟩
  have hj : Integrable (fun t => defect σ n f t + side n g t) := hf.add hg
  rw [integral_add hj hg.comp_neg, integral_add hf hg,
      integral_neg_eq_self, hside, hr]
  field_simp
  ring

/-- A scalar multiple of the input law, as a probability measure. -/
def scale (μ : ProbabilityMeasure ℝ) (b : ℝ) : ProbabilityMeasure ℝ :=
  μ.map (f := fun x => b*x) (by fun_prop)

theorem obs_of_zero {μ : ProbabilityMeasure ℝ} (hi : Integrable id (μ : Measure ℝ))
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (hz : (∫ t, defect σ n (charFun (μ : Measure ℝ)) t) = 0) :
    Prefix.absSumMoment μ n = σ * Real.sqrt (2 * n / Real.pi) := by
  have hiid := iid_fourier μ hi n
  dsimp only at hiid
  let c := σ * Real.sqrt (n / (2:ℝ))
  have hc : 0 < c := by unfold c; positivity
  have hg := gaussian_kernel hc
  dsimp only at hg
  have he (t : ℝ) : -(c*t)^2 = -(n : ℝ) * σ^2 * t^2 / 2 := by
    unfold c
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)/2)]
    ring
  simp_rw [he] at hg
  have heq : (fun t : ℝ => (1 - Real.exp (-(n:ℝ)*σ^2*t^2/2))/t^2 -
      (1 - ((charFun (μ : Measure ℝ) t)^n).re) / t^2) =
      defect σ n (charFun (μ : Measure ℝ)) := by
    funext t; unfold defect; ring
  have hsub := integral_sub hg.1 hiid.1
  change (∫ t, ((1 - Real.exp (-(n:ℝ)*σ^2*t^2/2))/t^2 -
      (1 - ((charFun (μ : Measure ℝ) t)^n).re)/t^2)) = _ at hsub
  rw [heq, hz, hg.2, hiid.2] at hsub
  have hh : 2 * Real.sqrt Real.pi * c =
      Real.pi * (σ * Real.sqrt (2 * n / Real.pi)) := by
    have hsq : (2 * Real.sqrt Real.pi * c)^2 =
        (Real.pi * (σ * Real.sqrt (2 * n / Real.pi)))^2 := by
      dsimp [c]
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)/2),
        Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)*n/Real.pi), Real.sq_sqrt Real.pi_pos.le]
      field_simp [Real.pi_ne_zero]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  rw [hh] at hsub
  exact mul_left_cancel₀ Real.pi_ne_zero (sub_eq_zero.mp hsub.symm).symm


theorem scale_obs (μ : ProbabilityMeasure ℝ) (hi : Integrable id (μ : Measure ℝ))
    {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Prefix.absSumMoment (scale μ b) n = b * Prefix.absSumMoment μ n := by
  have hs : Integrable id (scale μ b : Measure ℝ) := by
    unfold scale
    rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact hi.const_mul b
  have h1 := (iid_fourier μ hi n).2
  have h2 := (iid_fourier (scale μ b) hs n).2
  have hfun (t : ℝ) :
      charFun (scale μ b : Measure ℝ) t = charFun (μ : Measure ℝ) (b*t) := by
    rw [scale, ProbabilityMeasure.toMeasure_map, charFun_map_mul]
  let k (t : ℝ) := (1 - (charFun (μ : Measure ℝ) t ^ n).re) / t^2
  have he (t : ℝ) :
      (1 - (charFun (scale μ b : Measure ℝ) t ^ n).re) / t^2 = b^2 * k (b*t) := by
    rw [hfun]
    by_cases ht : t = 0
    · simp [k, ht]
    unfold k
    field_simp
  change (∫ t, k t) = Real.pi * Prefix.absSumMoment μ n at h1
  simp_rw [he] at h2
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hb), h1] at h2
  apply mul_left_cancel₀ Real.pi_ne_zero
  rw [← h2]
  field_simp

open scoped NNReal

/-- The atom excludes every positive-variance Gaussian. Its location at zero
    and the observation at time one also exclude all point masses. -/
def Counterexample (P : ProbabilityMeasure ℝ) : Prop :=
  ExactLaw P ∧ 0 < (P : Measure ℝ) {0} ∧
    (∀ (m : ℝ) (v : ℝ≥0), (P : Measure ℝ) ≠ gaussianReal m v)

theorem scale_atom (μ : ProbabilityMeasure ℝ) {b : ℝ} (hb : 0 < b) :
    (scale μ b : Measure ℝ) {0} = (μ : Measure ℝ) {0} := by
    rw [scale, ProbabilityMeasure.toMeasure_map, Measure.map_apply (by fun_prop)
        (measurableSet_singleton (0:ℝ))]
    congr 1
    ext x
    simp [hb.ne']

theorem counterexample_of_atom {P : ProbabilityMeasure ℝ}
    (hp : 0 < (P : Measure ℝ) {0}) (he : ExactLaw P) : Counterexample P := by
  refine ⟨he, hp, ?_⟩
  intro m v h
  rw [h] at hp
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var] at hp h
    by_cases hm : m = 0
    · have h1 := he 1 (by norm_num)
      rw [Prefix.absSumMoment_one, h, integral_dirac, hm] at h1
      norm_num at h1
    · simp [hm] at hp
  · have hg : gaussianReal m v {0} = 0 :=
      gaussianReal_absolutelyContinuous m hv (measure_singleton (0:ℝ))
    exact hp.ne' hg

/-- The iid problem in the units of the original statement. All inputs are explicit.
    This theorem does not assert their existence. -/
theorem counterexample_of_cells
    (μ : ProbabilityMeasure ℝ) (hi : Integrable id (μ : Measure ℝ))
    (hp : 0 < (μ : Measure ℝ) {0}) {σ : ℝ} (hσ : 0 < σ)
    (f g : ℝ → ℂ) (hsep : Separated f g)
    (hcf : charFun (μ : Measure ℝ) = glue f g)
    (r : ℕ → ℝ)
    (hmain : ∀ n : ℕ, 0 < n → Integrable (defect σ n f) ∧
        r n = -σ * (∫ t, defect σ n f t) / 2)
    (hside : ∀ n : ℕ, 0 < n → Integrable (side n g) ∧
        (∫ t, side n g t) = r n / σ) :
    let P := scale μ (Real.sqrt (Real.pi / 2) / σ)
    Counterexample P := by
  let b := Real.sqrt (Real.pi / 2) / σ
  have hb : 0 < b := by unfold b; positivity
  apply counterexample_of_atom (P := scale μ b) (by rw [scale_atom μ hb]; exact hp)
  intro n hn
  obtain ⟨hi1,h1⟩ := hmain n hn
  obtain ⟨hi2,h2⟩ := hside n hn
  have hz := (cancel hσ hsep hn hi1 hi2 h1 h2).2
  rw [← hcf] at hz
  change Prefix.absSumMoment (scale μ b) n = Real.sqrt n
  rw [scale_obs μ hi hb, obs_of_zero hi hσ hn hz]
  unfold b
  rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hσ.ne',
      ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [Real.pi_ne_zero]


section AtomicMeasure

variable {ι : Type*}

/-- Countably many proposed masses. -/
def massMeasure (x p : ι → ℝ) : Measure ℝ :=
  Measure.sum (fun i => ENNReal.ofReal (p i) • Measure.dirac (x i))

theorem prob_of_expansion (x p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : ℝ → ℂ) (h0 : F 0 = 1)
    (hexp : ∀ t : ℝ, HasSum
      (fun i => (p i : ℂ) * Complex.exp ((t : ℂ) * x i * Complex.I)) (F t)) :
    IsProbabilityMeasure (massMeasure x p) := by
  have hs : HasSum p 1 := by simpa [h0] using Complex.hasSum_re (hexp 0)
  constructor
  rw [massMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (hp i).le) hs.summable, hs.tsum_eq,
    ENNReal.ofReal_one]

theorem mass_pos (x p : ι → ℝ) (hp : ∀ i, 0 < p i) (j : ι) :
    0 < (massMeasure x p) {x j} := by
  rw [massMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum j)
  simp [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_singleton (x j)),
    ENNReal.ofReal_pos.mpr (hp j)]

theorem first_moment (x p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (hs : Summable (fun i => p i * |x i|)) : Integrable id (massMeasure x p) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_norm, massMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, id_eq, Real.norm_eq_abs]
  have hnon : ∀ i, 0 ≤ p i * |x i| := fun i => mul_nonneg (hp i).le (abs_nonneg _)
  simp_rw [← ENNReal.ofReal_mul (hp _).le]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnon hs]
  exact ENNReal.ofReal_lt_top

theorem mass_char (x p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : ℝ → ℂ) (h0 : F 0 = 1)
    (hexp : ∀ t : ℝ, HasSum
      (fun i => (p i : ℂ) * Complex.exp ((t : ℂ) * x i * Complex.I)) (F t)) :
    charFun (massMeasure x p) = F := by
  haveI := prob_of_expansion x p hp F h0 hexp
  funext t
  let e := fun y : ℝ => Complex.exp ((t : ℂ) * y * Complex.I)
  have hi : Integrable e (massMeasure x p) := by
    refine Integrable.of_bound (by unfold e; fun_prop) 1 (ae_of_all _ fun y => ?_)
    simpa [e] using (Complex.norm_exp_ofReal_mul_I (t*y)).le
  rw [charFun_apply_real]
  change (∫ y, e y ∂massMeasure x p) = F t
  rw [massMeasure] at hi ⊢
  rw [integral_sum_measure hi, ← (hexp t).tsum_eq]
  apply tsum_congr
  intro i
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp i).le]
  exact Complex.real_smul

/-- Positivity of the inversion bracket needs a single relative bound for all indices. -/
theorem positive_bracket {a w b d : ℝ} (ha : 0 < a) (hw : 0 < w)
    (he : |b| + |d| ≤ a / 2) : 0 < w * (a + b + d) := by
  apply mul_pos hw
  linarith [neg_le_abs b, neg_le_abs d]

/-- Start with positive weights and the countable Fourier expansion, with no
    assumption that they already sum to one or define a characteristic function. -/
theorem counterexample_of_expansion (x p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hz : ∃ j, x j = 0)
    (hs : Summable (fun i => p i * |x i|))
    {σ : ℝ} (hσ : 0 < σ) (f g : ℝ → ℂ)
    (hsep : Separated f g) (h0 : glue f g 0 = 1)
    (hexp : ∀ t : ℝ, HasSum
      (fun i => (p i : ℂ) * Complex.exp ((t : ℂ) * x i * Complex.I)) (glue f g t))
    (r : ℕ → ℝ)
    (hmain : ∀ n : ℕ, 0 < n → Integrable (defect σ n f) ∧
        r n = -σ * (∫ t, defect σ n f t) / 2)
    (hside : ∀ n : ℕ, 0 < n → Integrable (side n g) ∧
        (∫ t, side n g t) = r n / σ) :
    ∃ P : ProbabilityMeasure ℝ, Counterexample P := by
  let μ : ProbabilityMeasure ℝ := ⟨massMeasure x p, prob_of_expansion x p hp _ h0 hexp⟩
  obtain ⟨j,hj⟩ := hz
  have hatom := mass_pos x p hp j
  rw [hj] at hatom
  exact ⟨_, counterexample_of_cells μ (first_moment x p hp hs) hatom hσ f g hsep
    (mass_char x p hp _ h0 hexp) r hmain hside⟩

end AtomicMeasure


section Cosets

open scoped Real

variable {ι : Type*}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The coefficient indexed by u,k belongs to the point a(u)+k. -/
def loc (a : ι → ℝ) (j : ι × ℤ) := a j.1 + (j.2 : ℝ)

def phase (t x : ℝ) := Complex.exp ((t : ℂ) * x * Complex.I)

private lemma split_phase (q k : ℤ) (v a : ℝ) :
    phase (2 * π * q + v) (a + k) =
      phase (2 * π * q + v) a * phase v k := by
  unfold phase
  push_cast
  have h := Complex.exp_int_mul_two_pi_mul_I (q*k)
  calc
    _ = Complex.exp (((2:ℂ)*π*q + v) * a * Complex.I + (v:ℂ)*k*Complex.I +
            (↑(q*k) : ℂ) * (2 * π * Complex.I)) := by
      congr 1
      push_cast
      ring
    _ = _ := by rw [Complex.exp_add, h, mul_one, Complex.exp_add]

private lemma torus_phase (k : ℤ) (v : ℝ) :
    fourier k (v : AddCircle (2*π)) = phase v k := by
  rw [fourier_coe_apply]
  unfold phase
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma cell_exists (t : ℝ) :
    ∃ q : ℤ, ∃ v : ℝ, -π ≤ v ∧ v < π ∧ t = 2 * π * q + v := by
  let q := ⌊(t + π)/(2*π)⌋
  have h1 : (q:ℝ) ≤ (t + π)/(2*π) := Int.floor_le _
  have h2 : (t + π)/(2*π) < (q:ℝ)+1 := Int.lt_floor_add_one _
  have hpos : 0 < 2*π := by positivity
  rw [le_div_iff₀ hpos] at h1
  rw [div_lt_iff₀ hpos] at h2
  exact ⟨q, t-2*π*q, by linarith, by linarith, by ring⟩

/-- From the Fourier coefficient identities on each coset to the characteristic
    series at every real frequency. The phase correction at u is essential. -/
theorem expansion_of_cosets (a : ι → ℝ) (p : ι × ℤ → ℝ)
    (hp : ∀ j, 0 < p j) (hs : Summable p)
    (F : ι → C(AddCircle (2*π), ℂ)) (row : ι → ℝ → ℂ) (φ : ℝ → ℂ)
    (hcoeff : ∀ u k, fourierCoeff (F u) k = (p (u,k) : ℂ))
    (hphase : ∀ u, ∀ v : ℝ, -π ≤ v → v < π →
      F u (v : AddCircle (2*π)) = phase (-v) (a u) * row u v)
    (hrow : ∀ q : ℤ, ∀ v : ℝ, -π ≤ v → v < π →
      HasSum (fun u => phase (2*π*q) (a u) * row u v) (φ (2*π*q+v))) (t : ℝ) :
    HasSum (fun j => (p j : ℂ) * phase t (loc a j)) (φ t) := by
  have ht : Summable (fun j => (p j : ℂ) * phase t (loc a j)) := by
    apply hs.of_norm_bounded
    intro j
    have hnorm : ‖phase t (loc a j)‖ = 1 := by
      simpa [phase] using Complex.norm_exp_ofReal_mul_I (t * loc a j)
    rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp j)]
  obtain ⟨q,v,hv,hv',rfl⟩ := cell_exists t
  have heach (u : ι) : HasSum
      (fun k : ℤ => (p (u,k) : ℂ) * phase (2*π*q+v) (loc a (u,k)))
      (phase (2*π*q) (a u) * row u v) := by
    have hsum : Summable (fourierCoeff (F u)) := by
      apply (hs.prod_factor u).of_norm_bounded
      intro k
      rw [hcoeff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp (u,k))]
    have h := (has_pointwise_sum_fourier_series_of_summable hsum
      (v : AddCircle (2*π))).mul_left (phase (2*π*q+v) (a u))
    have hfac : phase (2*π*q+v) (a u) * phase (-v) (a u) =
        phase (2*π*q) (a u) := by
      unfold phase
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hphase u v hv hv', ← mul_assoc, hfac] at h
    apply h.congr_fun
    intro k
    change (p (u,k) : ℂ) * phase (2*π*q+v) (a u + k) =
      phase (2*π*q+v) (a u) * (fourierCoeff (F u) k • fourier k (v : AddCircle (2*π)))
    rw [hcoeff, torus_phase, split_phase q k, smul_eq_mul]
    ring
  have he := (ht.hasSum.prod_fiberwise heach).unique (hrow q v hv hv')
  exact he ▸ ht.hasSum

end Cosets


/-- The displayed residual estimate in Section 2.3 works for every positive n
once σ dominates both the fixed constant and the square-root logarithm. -/
theorem residual_bound {σ C W I : ℝ} {n : ℕ} (hn : 0 < n)
    (hσ : 1 ≤ σ) (hC0 : 0 ≤ C) (hC : C ≤ σ) (hW : W ≤ σ)
    (hI : |I| ≤ C * σ / σ^(25*n) + C * W / (σ * σ^(125*n))) :
    |(-σ * I)/2| ≤ 1 / σ^(9*n) := by
  have hp : 0 < σ := by linarith
  have h1 : σ * (C * σ / σ^(25*n)) ≤ 1 / σ^(9*n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ σ^3 * σ^(9*n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ σ * (σ * σ) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hC hp.le) hp.le
          _ = _ := by ring
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hσ (by omega)
  have h2 : σ * (C * W / (σ * σ^(125*n))) ≤ 1 / σ^(9*n) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ hp.ne',
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ σ^2 * σ^(9*n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [sq]
        exact (mul_le_mul_of_nonneg_left hW hC0).trans (mul_le_mul_of_nonneg_right hC hp.le)
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hσ (by omega)
  rw [abs_div, abs_mul, abs_neg, abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := mul_le_mul_of_nonneg_left hI hp.le
  rw [mul_add] at hh
  linarith

section Assembly

open scoped Real

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Analytic input after choosing the correction. The functions B, e and d
are respectively the central density and the two real corrections in (2.9) of Section 2.3.
The Fourier coefficients are those of the continuous periodic row function.
The normalization of a mass function and the characteristic-function
interpretation of the glued function are conclusions of the proof. -/
structure Rows {ι : Type*} (a : ι → ℝ) (σ : ℝ) (f : ℝ → ℂ) (r : ℕ → ℝ) where
  g : ℝ → ℂ
  sep : Separated f g
  origin : glue f g 0 = 1
  correction : ∀ n : ℕ, 0 < n → Integrable (side n g) ∧ (∫ t, side n g t) = r n / σ
  w : ι → ℝ
  B : ι × ℤ → ℝ
  e : ι × ℤ → ℝ
  d : ι × ℤ → ℝ
  posW : ∀ u, 0 < w u
  posB : ∀ j, 0 < B j
  errors : ∀ j, |e j| + |d j| ≤ B j / 2
  envelope : Summable (fun j => w j.1 * B j * (1 + |loc a j|))
  F : ι → C(AddCircle (2*π), ℂ)
  row : ι → ℝ → ℂ
  coeff : ∀ u k, fourierCoeff (F u) k =
      ((w u * (B (u,k) + e (u,k) + d (u,k)) : ℝ) : ℂ)
  twist : ∀ u, ∀ v : ℝ, -π ≤ v → v < π →
      F u (v : AddCircle (2*π)) = phase (-v) (a u) * row u v
  synthesis : ∀ q : ℤ, ∀ v : ℝ, -π ≤ v → v < π →
      HasSum (fun u => phase (2*π*q) (a u) * row u v) (glue f g (2*π*q+v))

/-- The paper supplies the analytic estimates and rows. The same
choice of the data works at every observation time. -/
theorem counterexample_of_analytic_inputs {ι : Type*} (a : ι → ℝ) (ha : ∃ u, a u = 0)
    {σ C W : ℝ} (hσ : 1 ≤ σ) (hC0 : 0 ≤ C) (hC : C ≤ σ) (hW : W ≤ σ)
    (f : ℝ → ℂ)
    (hmain : ∀ n : ℕ, 0 < n → Integrable (defect σ n f) ∧
      |∫ t, defect σ n f t| ≤ C * σ / σ^(25*n) + C * W / (σ * σ^(125*n)))
    (hbuild : ∀ r : ℕ → ℝ, (∀ n : ℕ, 0 < n → |r n| ≤ 1 / σ^(9*n)) →
      Nonempty (Rows a σ f r)) :
    ∃ P : ProbabilityMeasure ℝ, Counterexample P := by
  have hσ0 : 0 < σ := by linarith
  let r := fun n : ℕ => -σ * (∫ t, defect σ n f t) / 2
  obtain ⟨D⟩ := hbuild r (fun n hn => residual_bound hn hσ hC0 hC hW (hmain n hn).2)
  let p := fun j : ι × ℤ => D.w j.1 * (D.B j + D.e j + D.d j)
  have hp (j) : 0 < p j := positive_bracket (D.posB j) (D.posW j.1) (D.errors j)
  have hub (j) : p j ≤ 2 * (D.w j.1 * D.B j) := by
    unfold p
    rw [mul_left_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (D.posW j.1).le
    linarith [D.errors j, le_abs_self (D.e j), le_abs_self (D.d j), D.posB j]
  have hs : Summable p := by
    apply (D.envelope.mul_left 2).of_norm_bounded
    intro j
    rw [Real.norm_eq_abs, abs_of_pos (hp j)]
    apply (hub j).trans
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (mul_pos (D.posW j.1) (D.posB j)).le
        (le_add_of_nonneg_right (abs_nonneg _))) (by norm_num)
  have hsm : Summable (fun j => p j * |loc a j|) := by
    apply (D.envelope.mul_left 2).of_norm_bounded
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp j).le (abs_nonneg _))]
    apply (mul_le_mul_of_nonneg_right (hub j) (abs_nonneg (loc a j))).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
        (mul_pos (D.posW j.1) (D.posB j)).le) (by norm_num)
  have hzero : ∃ j, loc a j = 0 := by
    obtain ⟨u, hu⟩ := ha
    exact ⟨(u,0), by simp [loc, hu]⟩
  exact counterexample_of_expansion (loc a) p hp hzero hsm hσ0 f D.g D.sep D.origin
    (expansion_of_cosets a p hp hs D.F D.row _ D.coeff D.twist D.synthesis)
    r (fun n hn => ⟨(hmain n hn).1, rfl⟩) D.correction

/-- The main and return bounds in the proof in Section 2.3. The return coefficient D is
c_D (An)^(-J). The integral of Φ^n is Q, the central difference is U
and the integrated return error is E. -/
theorem join_estimates {σ C W I D Q U E : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hC : 1 ≤ C)
    (hsplit : I = σ * U + (D * Q + E) / (4 * Real.pi^2 * σ))
    (hcentral : |U + D / (4 * Real.pi^2 * σ^2) * Q| ≤ 1 / σ^(25*n))
    (hreturn : |E| ≤ 4 * Real.pi^2 * C * W / σ^(125*n)) :
    |I| ≤ C * σ / σ^(25*n) + C * W / (σ * σ^(125*n)) := by
  have he : I = σ * (U + D / (4 * Real.pi^2 * σ^2) * Q) +
                       E / (4 * Real.pi^2 * σ) := by
    rw [hsplit]
    field_simp [Real.pi_ne_zero]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos hσ]
    calc
      _ ≤ σ * (1 / σ^(25*n)) := mul_le_mul_of_nonneg_left hcentral hσ.le
      _ = 1 * σ / σ^(25*n) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hσ.le)
        (by positivity)
  · rw [abs_div, abs_of_pos (show 0 < 4 * Real.pi^2 * σ by positivity)]
    calc
      _ ≤ (4 * Real.pi^2 * C * W / σ^(125*n)) / (4 * Real.pi^2 * σ) :=
        div_le_div_of_nonneg_right hreturn (by positivity)
      _ = _ := by field_simp [Real.pi_ne_zero]

/-- With the central, return and auxiliary constructions supplied by the
paper, the formal calculation now starts before the two leading terms
cancel. No smallness of the resulting residual is assumed. -/
theorem counterexample_of_interval_estimates {ι : Type*} (a : ι → ℝ) (ha : ∃ u, a u = 0)
    {σ C W : ℝ} (hσ : 1 ≤ σ) (hC0 : 1 ≤ C) (hC : C ≤ σ) (hW : W ≤ σ)
    (f : ℝ → ℂ) (D Q U E : ℕ → ℝ)
    (hi : ∀ n : ℕ, 0 < n → Integrable (defect σ n f))
    (hsplit : ∀ n : ℕ, 0 < n → (∫ t, defect σ n f t) =
      σ * U n + (D n * Q n + E n) / (4 * Real.pi^2 * σ))
    (hcentral : ∀ n : ℕ, 0 < n →
        |U n + D n / (4 * Real.pi^2 * σ^2) * Q n| ≤ 1 / σ^(25*n))
    (hreturn : ∀ n : ℕ, 0 < n → |E n| ≤ 4 * Real.pi^2 * C * W / σ^(125*n))
    (hbuild : ∀ r : ℕ → ℝ, (∀ n : ℕ, 0 < n → |r n| ≤ 1 / σ^(9*n)) →
      Nonempty (Rows a σ f r)) :
    ∃ P : ProbabilityMeasure ℝ, Counterexample P := by
  refine counterexample_of_analytic_inputs a ha hσ (by linarith : 0 ≤ C) hC hW f ?_ hbuild
  intro n hn
  exact ⟨hi n hn, join_estimates (by linarith) hC0 (hsplit n hn)
    (hcentral n hn) (hreturn n hn)⟩

end Assembly

/-- Separate check of the historical scope. A law supported on
σ⁻¹ ℤ[1/5] necessarily returns to one along a sequence of high
frequencies. Neither the sign of any Fourier integral nor the size of
any individual mass enters this proof. -/
theorem group_returns (P : ProbabilityMeasure ℝ) (σ : ℝ)
    (h : ∀ᵐ x ∂(P : Measure ℝ), ∃ (d : ℕ) (k : ℤ), (5:ℝ)^d * (σ*x) = k) :
    Tendsto (fun n : ℕ => charFun (P : Measure ℝ) (2 * Real.pi * σ * 5^n))
      atTop (nhds 1) := by
  let G := fun (n : ℕ) (x : ℝ) => Complex.exp
    (((2 * Real.pi * σ * (5:ℝ)^n : ℝ) : ℂ) * x * Complex.I)
  have hlim : ∀ᵐ x ∂(P : Measure ℝ), Tendsto (fun n => G n x) atTop (nhds 1) := by
    filter_upwards [h] with x hx
    obtain ⟨d,k,hk⟩ := hx
    apply (tendsto_const_nhds (x := (1:ℂ))).congr'
    filter_upwards [eventually_ge_atTop d] with n hn
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    have hi : (2 * Real.pi * σ * 5^(d+r)) * x =
        (((k * 5^r : ℤ) : ℝ) * (2 * Real.pi)) := by
      push_cast
      rw [← hk, pow_add]
      ring
    unfold G
    rw [← Complex.ofReal_mul, hi]
    push_cast
    rw [show (k : ℂ) * 5 ^ r * (2 * Real.pi) * Complex.I =
        ((k * 5^r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
  have ht := tendsto_integral_of_dominated_convergence (μ := (P : Measure ℝ))
    (F := G) (f := fun _ => (1:ℂ)) (fun _ => (1:ℝ))
    (fun n => by unfold G; fun_prop) (integrable_const _)
    (fun n => Eventually.of_forall (fun x => by
      unfold G
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])) hlim
  simp only [integral_const, probReal_univ, one_smul] at ht
  simp_rw [charFun_apply_real]
  exact ht

/-- Cramér's strict bound at large positive frequencies fails. -/
theorem no_cramer (P : ProbabilityMeasure ℝ) {σ : ℝ} (hp : 0 < σ)
    (h : ∀ᵐ x ∂(P : Measure ℝ), ∃ (d : ℕ) (k : ℤ), (5:ℝ)^d * (σ*x) = k)
    {c : ℝ} (hc : c < 1) (T : ℝ) :
    ∃ t : ℝ, T < t ∧ c < ‖charFun (P : Measure ℝ) t‖ := by
  have h1 : Tendsto (fun n : ℕ => 2 * Real.pi * σ * 5^n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 5)).const_mul_atTop
      (by positivity)
  have h2 := (group_returns P σ h).norm
  rw [norm_one] at h2
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually (eventually_gt_atTop T)).and
    (h2.eventually (lt_mem_nhds hc))).exists
  exact ⟨_, hn1, hn2⟩

#print axioms no_cramer
#print axioms counterexample_of_interval_estimates

end
end AbsoluteMoment.Atomic
