import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Int.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Discrete Mellin equations for a base-five return series

The main theorem `AtomicMellin.return_power_law_of_nonzero_modes` takes a Borel
probability on the 5-adic units, a positive real exponent, and vanishing of all
nonconstant integer harmonics. It evaluates the series on the nonzero elements of
ℤ[1/5] at every positive time. The companion `return_power_law_iff` proves necessity.

The proof first computes the Mellin transform for a countable family of complex
rates with a common positive lower bound on their real parts. Poisson summation
then gives the profile. The final sections verify the hypotheses from the 5-adic
characters and derive the Fourier coefficient formula for an arbitrary law.
-/

open Set Real Complex MeasureTheory Filter TopologicalSpace
open scoped FourierTransform Topology

noncomputable section
namespace AtomicMellin

/-! ## Gamma integral for a complex rate in the open right half-plane -/

private def kernel (s z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s - 1) * cexp (-(z * t))

private def majorant (a b t : ℝ) : ℝ := t ^ a * rexp (-b * t)

private lemma majorant_integrable {a b : ℝ} (ha : -1 < a) (hb : 0 < b) :
    IntegrableOn (majorant a b) (Ioi 0) := by
  simpa only [majorant, Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow ha (le_refl (1 : ℝ)) hb

private lemma kernel_measurable (s z : ℂ) :
    AEStronglyMeasurable (kernel s z) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  apply continuousOn_of_forall_continuousAt
  intro t ht
  change 0 < t at ht
  unfold kernel
  apply ContinuousAt.mul
  · exact ((hasDerivAt_id' (t : ℂ)).differentiableAt.cpow_const
      (c := s - 1) (Or.inl (by simpa using ht))).continuousAt.comp continuous_ofReal.continuousAt
  · fun_prop

private lemma kernel_bound {z : ℂ} {b t : ℝ} (s : ℂ) (hz : b ≤ z.re) (ht : 0 < t) :
    ‖kernel s z t‖ ≤ majorant (s.re - 1) b t := by
  rw [kernel, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, norm_exp,
    neg_re, re_mul_ofReal, majorant, ← neg_mul]
  gcongr

private lemma kernel_integrable {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    IntegrableOn (kernel s z) (Ioi 0) := by
  refine Integrable.mono' (majorant_integrable (a := s.re - 1) (by linarith) hz)
    (kernel_measurable s z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact kernel_bound s (le_refl _) ht

private lemma differentiable_laplace {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => ∫ t in Ioi 0, kernel s w t) z := by
  obtain ⟨b, hb, hbz⟩ := exists_between hz
  have hn : {w : ℂ | b < w.re} ∈ 𝓝 z :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hbz
  let derivKernel : ℂ → ℝ → ℂ := fun w t => kernel s w t * (-t : ℂ)
  have hm : AEStronglyMeasurable (derivKernel z) (volume.restrict (Ioi 0)) :=
    (kernel_measurable s z).mul (continuous_ofReal.neg.aestronglyMeasurable)
  have hbnd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ w ∈ {w : ℂ | b < w.re},
      ‖derivKernel w t‖ ≤ majorant s.re b t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    intro w hw
    change b < w.re at hw
    dsimp only [derivKernel]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_right (kernel_bound s hw.le ht) ht.le).trans_eq ?_
    unfold majorant
    rw [mul_right_comm, ← Real.rpow_add_one ht.ne', sub_add_cancel]
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ w ∈ {w : ℂ | b < w.re},
      HasDerivAt (fun x => kernel s x t) (derivKernel w t) w := by
    filter_upwards with t w _
    simpa only [kernel, derivKernel, one_mul, mul_assoc] using
      (((hasDerivAt_id' w).mul_const (t : ℂ)).neg.cexp.const_mul ((t : ℂ) ^ (s - 1)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (.of_forall (kernel_measurable s)) (kernel_integrable hs hz) hm hbnd
    (majorant_integrable (by linarith : -1 < s.re) hb) hdiff).2.differentiableAt

/-- Laplace transform of a power for any complex rate of positive real part. -/
theorem gamma_laplace {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * cexp (-(z * t))) =
      z ^ (-s) * Complex.Gamma s := by
  let U := {w : ℂ | 0 < w.re}
  have ho : IsOpen U := continuous_re.isOpen_preimage _ isOpen_Ioi
  have h₁ : AnalyticOnNhd ℂ (fun w => ∫ t in Ioi 0, kernel s w t) U :=
    DifferentiableOn.analyticOnNhd
      (fun _ hw => (differentiable_laplace hs hw).differentiableWithinAt) ho
  have h₂ : AnalyticOnNhd ℂ (fun w => w ^ (-s) * Complex.Gamma s) U := by
    refine DifferentiableOn.analyticOnNhd ?_ ho
    intro w hw
    exact (((hasDerivAt_id' w).differentiableAt.cpow_const (Or.inl hw)).mul_const _).differentiableWithinAt
  refine h₁.eqOn_of_preconnected_of_frequently_eq h₂ (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := ((1 : ℝ) : ℂ)) (by simp [U]) ?_ hz
  have ht : Tendsto Complex.ofReal (𝓝[≠] (1 : ℝ)) (𝓝[≠] ((1 : ℝ) : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ _ => by simp_all
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin (s := {(1 : ℝ)}ᶜ),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x _ hx
  change (0 : ℝ) < x at hx
  rw [show (∫ t in Ioi 0, kernel s x t) = _ from integral_cpow_mul_exp_neg_mul_Ioi hs hx,
    one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
    cpow_neg]

/-! ## Mellin transform of an absolutely summable mixture -/

variable {ι : Type*} {w Z : ι → ℂ} {d J p : ℝ}

/-- The contribution of one scale before summing over the dilation index. -/
def mixture (w Z : ι → ℂ) (t : ℝ) : ℂ :=
  ∑' i, w i * cexp (-(Z i * t))

private lemma kernel_sum_integrable (hw : Summable fun i => ‖w i‖)
    (hd : 0 < d) (hZ : ∀ i, d ≤ (Z i).re) {s : ℂ} (hs : 0 < s.re) :
    Summable fun i => ∫ t in Ioi (0 : ℝ), ‖w i * kernel s (Z i) t‖ := by
  have hi := majorant_integrable (a := s.re - 1) (by linarith) hd
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun t => norm_nonneg _))
    ?_ (hw.mul_right (∫ t in Ioi 0, majorant (s.re - 1) d t))
  intro i
  rw [← integral_const_mul]
  refine integral_mono_ae ((kernel_integrable hs (hd.trans_le (hZ i))).const_mul (w i)).norm
    (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_left (kernel_bound s (hZ i) ht) (norm_nonneg _)

/-- The Mellin transform of a countable complex exponential mixture. -/
theorem mellin_mixture [Countable ι] (hw : Summable fun i => ‖w i‖)
    (hd : 0 < d) (hZ : ∀ i, d ≤ (Z i).re) {s : ℂ} (hs : 0 < s.re) :
    mellin (mixture w Z) s = Complex.Gamma s * ∑' i, w i * (Z i) ^ (-s) := by
  have hi : ∀ i, IntegrableOn (fun t => w i * kernel s (Z i) t) (Ioi 0) :=
    fun i => (kernel_integrable hs (hd.trans_le (hZ i))).const_mul (w i)
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∑' i, w i * kernel s (Z i) t := by
      unfold mellin mixture
      congr 1
      ext1 t
      rw [smul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun i => by unfold kernel; ring
    _ = ∑' i, ∫ t in Ioi (0 : ℝ), w i * kernel s (Z i) t :=
      (integral_tsum_of_summable_integral_norm hi (kernel_sum_integrable hw hd hZ hs)).symm
    _ = _ := by
      rw [← tsum_mul_left]
      refine tsum_congr fun i => ?_
      erw [integral_const_mul (w i) (kernel s (Z i))]
      unfold kernel
      erw [gamma_laplace hs (hd.trans_le (hZ i))]
      ring

theorem summable_mellin_terms (hw : Summable fun i => ‖w i‖)
    (hd : 0 < d) (hZ : ∀ i, d ≤ (Z i).re) {s : ℂ} (hs : 0 < s.re) :
    Summable fun i => w i * (Z i) ^ (-s) := by
  apply (summable_mul_right_iff (Complex.Gamma_ne_zero_of_re_pos hs)).mp
  refine Summable.of_norm_bounded (kernel_sum_integrable hw hd hZ hs) ?_
  intro i
  have h := norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0))
    (fun t => w i * kernel s (Z i) t)
  erw [integral_const_mul (w i) (kernel s (Z i))] at h
  unfold kernel at h
  erw [gamma_laplace hs (hd.trans_le (hZ i)), ← mul_assoc] at h
  exact h

/-! ## Periodization of the weighted profile in logarithmic coordinates -/

/-- One scale expressed in logarithmic coordinates. A dilation by `exp p` shifts `x` by one. -/
def logProfile (w Z : ι → ℂ) (J p x : ℝ) : ℂ :=
  (rexp (J * (p * x)) : ℂ) * mixture w Z (rexp (p * x))

private lemma single_bound {z : ℂ} (u : ℂ) (hz : d ≤ z.re) {t : ℝ} (ht : 0 < t) :
    ‖u * cexp (-(z * t))‖ ≤ ‖u‖ * rexp (-d * t) := by
  rw [norm_mul, norm_exp, neg_re, re_mul_ofReal, ← neg_mul]
  gcongr

private lemma mixture_bound (hw : Summable fun i => ‖w i‖)
    (hZ : ∀ i, d ≤ (Z i).re) {t : ℝ} (ht : 0 < t) :
    ‖mixture w Z t‖ ≤ (∑' i, ‖w i‖) * rexp (-d * t) := by
  have h := hw.mul_right (rexp (-d * t))
  have h' := Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => single_bound (w i) (hZ i) ht) h
  exact (norm_tsum_le_tsum_norm h').trans
    ((h'.tsum_le_tsum (fun i => single_bound (w i) (hZ i) ht) h).trans_eq (tsum_mul_right))

private lemma logProfile_continuous (hw : Summable fun i => ‖w i‖)
    (hd : 0 < d) (hZ : ∀ i, d ≤ (Z i).re) : Continuous (logProfile w Z J p) := by
  unfold logProfile
  apply Continuous.mul
  · fun_prop
  unfold mixture
  refine continuous_tsum (fun i => ?_) hw ?_
  · fun_prop
  intro i x
  have ht := Real.exp_pos (p * x)
  apply (single_bound (w i) (hZ i) ht).trans
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.le))

open Asymptotics

private lemma logProfile_bound (hw : Summable fun i => ‖w i‖)
    (hZ : ∀ i, d ≤ (Z i).re) (x : ℝ) :
    ‖logProfile w Z J p x‖ ≤ (∑' i, ‖w i‖) *
      (rexp (J * (p * x)) * rexp (-d * rexp (p * x))) := by
  rw [logProfile, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_left_comm (∑' i, ‖w i‖)]
  exact mul_le_mul_of_nonneg_left (mixture_bound hw hZ (Real.exp_pos _)) (Real.exp_pos _).le

private lemma logProfile_decay (hw : Summable fun i => ‖w i‖) (hd : 0 < d)
    (hZ : ∀ i, d ≤ (Z i).re) (hJ : 0 < J) (hp : 0 < p) :
    logProfile w Z J p =O[cocompact ℝ] (fun x => |x| ^ (-(2 : ℝ))) := by
  have hW : 0 ≤ ∑' i, ‖w i‖ := tsum_nonneg (fun i => norm_nonneg _)
  rw [cocompact_eq_atBot_atTop, isBigO_sup]
  constructor
  · apply IsBigO.of_bound (∑' i, ‖w i‖)
    have h := (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hJ hp) (-2)).bound one_pos
    filter_upwards [tendsto_neg_atBot_atTop.eventually h, eventually_lt_atBot (0 : ℝ)] with x hx hneg
    refine (logProfile_bound hw hZ x).trans (mul_le_mul_of_nonneg_left ?_ hW)
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le))).trans ?_
    rw [abs_of_neg hneg]
    simpa only [neg_mul_neg, mul_assoc, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] using hx
  · apply IsBigO.of_bound (∑' i, ‖w i‖)
    have ht : Tendsto (fun x => rexp (p * x)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hp)
    have h₁ := (isLittleO_exp_neg_mul_rpow_atTop hd (-J - 1)).bound one_pos
    have h₂ := (isLittleO_exp_neg_mul_rpow_atTop hp (-2)).bound one_pos
    filter_upwards [ht.eventually h₁, h₂, eventually_gt_atTop (0 : ℝ)] with x hx hx' hpos
    refine (logProfile_bound hw hZ x).trans (mul_le_mul_of_nonneg_left ?_ hW)
    rw [abs_of_pos hpos]
    simp only [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)] at hx
    simp only [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at hx'
    refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans (le_trans ?_ hx')
    rw [← Real.exp_mul, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))

/-- The Mellin parameter at real frequency `ξ` in the scaled logarithmic coordinate. -/
def parameter (J p ξ : ℝ) : ℂ := J - ((2 * π * ξ / p : ℝ) : ℂ) * I

@[simp] lemma parameter_re (J p ξ : ℝ) : (parameter J p ξ).re = J := by
  simp [parameter]

lemma fourier_logProfile_mellin (w Z : ι → ℂ) (J : ℝ) (hp : 0 < p) (ξ : ℝ) :
    𝓕 (logProfile w Z J p) ξ = (p : ℂ)⁻¹ * mellin (mixture w Z) (parameter J p ξ) := by
  have hi : (parameter J p ξ).im / (2 * π) = -ξ / p := by
    simp [parameter]
    field_simp
  rw [mellin_eq_fourier, parameter_re, hi, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  let g : ℝ → ℂ := fun u => cexp (↑(-2 * π * u * (-ξ / p)) * I) •
    (rexp (-J * u) • mixture w Z (rexp (-u)))
  have hg := Measure.integral_comp_mul_left g (-p)
  erw [abs_inv, abs_neg, abs_of_pos hp, Complex.real_smul, Complex.ofReal_inv] at hg
  refine Eq.trans ?_ hg
  congr 1
  ext1 x
  dsimp only [g, logProfile]
  erw [show -J * (-p * x) = J * (p * x) by ring,
    show -(-p * x) = p * x by ring, Complex.real_smul,
    show -2 * π * (-p * x) * (-ξ / p) = -2 * π * x * ξ by field_simp]

/-- The displacement term in the definition of F_k in Section 5 with `a = J p`. -/
def phase (J p C ξ : ℝ) (z : ℂ) :=
  cexp ((-((J * p : ℝ) : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) *
    (Complex.log (z / C) / p))

/-- Weighted phase sum. Its values at integer frequencies are the harmonics. -/
def harmonic (w Z : ι → ℂ) (J p C ξ : ℝ) : ℂ :=
  ∑' i, w i * phase J p C ξ (Z i)

variable {C : ℝ}

private lemma parameter_factorization (hp : 0 < p) (hC : 0 < C) (ξ : ℝ) {z : ℂ}
    (hz : 0 < z.re) : z ^ (-parameter J p ξ) =
      (C : ℂ) ^ (-parameter J p ξ) * phase J p C ξ z := by
  have hp' := Complex.ofReal_ne_zero.mpr hp.ne'
  have hC' := Complex.ofReal_ne_zero.mpr hC.ne'
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  have hlog := Complex.log_mul_ofReal C hC (z / C) (div_ne_zero hz' hC')
  rw [div_mul_cancel₀ _ hC', Complex.ofReal_log hC.le] at hlog
  rw [phase, Complex.cpow_def_of_ne_zero hz', Complex.cpow_def_of_ne_zero hC',
    ← Complex.exp_add, hlog]
  congr 1
  unfold parameter
  rw [Complex.ofReal_mul J p, Complex.ofReal_div]
  field_simp
  ring

/-- Absolute convergence of the phase sum at every real frequency. -/
theorem summable_harmonic (hw : Summable fun i => ‖w i‖) (hd : 0 < d)
    (hZ : ∀ i, d ≤ (Z i).re) (hJ : 0 < J) (hp : 0 < p) (hC : 0 < C) (ξ : ℝ) :
    Summable fun i => w i * phase J p C ξ (Z i) := by
  have hne : (C : ℂ) ^ (-parameter J p ξ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr hC.ne'))
  apply (summable_mul_left_iff hne).mp
  refine (summable_mellin_terms hw hd hZ (s := parameter J p ξ) (by simpa)).congr ?_
  intro i
  rw [parameter_factorization hp hC ξ (hd.trans_le (hZ i))]
  ring

/-- The Fourier transform at arbitrary frequency, with the normalization of Section 5. -/
theorem fourier_logProfile [Countable ι] (hw : Summable fun i => ‖w i‖) (hd : 0 < d)
    (hZ : ∀ i, d ≤ (Z i).re) (hJ : 0 < J) (hp : 0 < p) (hC : 0 < C) (ξ : ℝ) :
    𝓕 (logProfile w Z J p) ξ = Complex.Gamma (parameter J p ξ) / p *
      (C : ℂ) ^ (-parameter J p ξ) * harmonic w Z J p C ξ := by
  rw [fourier_logProfile_mellin _ _ _ hp, mellin_mixture hw hd hZ (by simpa using hJ),
    harmonic, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [parameter_factorization hp hC ξ (hd.trans_le (hZ i))]
  ring

/-- Weight for a site at dilation `q`, with `exp(-J p q)` and `exp(-p q)`
corresponding to the inverse-square weight and the scaled rate. -/
def scaleTerm (w Z : ι → ℂ) (J p t : ℝ) (qi : ℤ × ι) : ℂ :=
  (rexp (J * (-p * qi.1)) : ℂ) *
    (w qi.2 * cexp (-(Z qi.2 * (↑(t * rexp (-p * qi.1)) : ℂ))))

/-- Direct sum over all dilation-site pairs. -/
def profile (w Z : ι → ℂ) (J p t : ℝ) : ℂ :=
  ∑' qi, scaleTerm w Z J p t qi

variable {t : ℝ}

private lemma logProfile_translate (w Z : ι → ℂ) (J : ℝ) (hp : 0 < p) (ht : 0 < t)
    (q : ℤ) :
    logProfile w Z J p (Real.log t / p + ↑(-q)) =
      (↑(t ^ J) : ℂ) * ∑' i, scaleTerm w Z J p t (q,i) := by
  have h : p * (Real.log t / p + ↑(-q)) = Real.log t + -p * q := by
    rw [Int.cast_neg, mul_add, mul_div_cancel₀ _ hp.ne']
    ring
  unfold logProfile mixture scaleTerm
  simp only [h, Real.rpow_def_of_pos ht, mul_add, mul_comm (Real.log t) J, Real.exp_add,
    Real.exp_log ht, Complex.ofReal_mul, tsum_mul_left, mul_assoc]

private lemma summable_logProfile_translates (hw : Summable fun i => ‖w i‖) (hd : 0 < d)
    (hZ : ∀ i, d ≤ (Z i).re) (hJ : 0 < J) (hp : 0 < p) (x : ℝ) :
    Summable fun q : ℤ => logProfile w Z J p (x + q) := by
  let f : C(ℝ, ℂ) := ⟨logProfile w Z J p, logProfile_continuous hw hd hZ⟩
  have hK : ∀ K : Compacts ℝ,
      Summable fun n : ℤ => ‖(f.comp (ContinuousMap.addRight n)).restrict K‖ :=
    fun K => summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      ((isBigO_norm_restrict_cocompact f two_pos
        (logProfile_decay hw hd hZ hJ hp) K).comp_tendsto Int.tendsto_coe_cofinite)
  exact ContinuousMap.summable_apply (ContinuousMap.summable_of_locally_summable_norm hK) x

private lemma summable_scale_sums (hw : Summable fun i => ‖w i‖) (hd : 0 < d)
    (hZ : ∀ i, d ≤ (Z i).re) (hJ : 0 < J) (hp : 0 < p) (ht : 0 < t) :
    Summable fun q : ℤ => ∑' i, scaleTerm w Z J p t (q,i) := by
  have h := summable_logProfile_translates hw hd hZ hJ hp (Real.log t / p)
  apply (summable_mul_left_iff (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht J).ne')).mp
  exact (h.comp_injective (Equiv.neg ℤ).injective).congr (logProfile_translate w Z J hp ht)

/-- Uniform positivity of the real parts implies absolute convergence of the full double sum. -/
theorem summable_scaleTerm (hw : Summable fun i => ‖w i‖) (hd : 0 < d)
    (hZ : ∀ i, d ≤ (Z i).re) (hJ : 0 < J) (hp : 0 < p) (ht : 0 < t) :
    Summable fun qi => ‖scaleTerm w Z J p t qi‖ := by
  let B : ℤ → ℝ := fun q =>
    ‖scaleTerm (fun _ : Unit => 1) (fun _ => d) J p t (q,())‖
  have hB : Summable B := by
    letI : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal
    simpa only [B, tsum_fintype, Fintype.sum_unique] using
      (summable_scale_sums (w := fun _ : Unit => 1) (Z := fun _ => d)
        (hasSum_fintype _).summable hd (fun _ => le_refl _) hJ hp ht).norm
  have hmaj : Summable (fun qi : ℤ × ι => B qi.1 * ‖w qi.2‖) := by
    refine (summable_prod_of_nonneg (fun _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ⟨fun q => hw.mul_left (B q), ?_⟩
    simp only [tsum_mul_left]
    exact hB.mul_right _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hmaj
  rintro ⟨q, i⟩
  have h₁ := single_bound (w i) (hZ i) (mul_pos ht (Real.exp_pos (-p * q)))
  simp only [B, scaleTerm, norm_mul, one_mul, norm_exp, neg_re, re_mul_ofReal, ofReal_re]
  rw [mul_assoc, mul_comm _ ‖w i‖, ← neg_mul d]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [norm_mul, norm_exp, neg_re, re_mul_ofReal] using h₁

/-- Poisson summation with all nonconstant frequencies zero. -/
theorem logProfile_periodization [Countable ι] (hw : Summable fun i => ‖w i‖) (hd : 0 < d)
    (hZ : ∀ i, d ≤ (Z i).re) (hJ : 0 < J) (hp : 0 < p) (hC : 0 < C)
    (hF : ∀ k : ℤ, k ≠ 0 → harmonic w Z J p C k = 0) (x : ℝ) :
    ∑' q : ℤ, logProfile w Z J p (x + q) =
      Complex.Gamma J / p * (C : ℂ) ^ (-(J : ℂ)) * harmonic w Z J p C 0 := by
  have hz : ∀ k : ℤ, k ≠ 0 → 𝓕 (logProfile w Z J p) k = 0 := by
    intro k hk
    rw [fourier_logProfile hw hd hZ hJ hp hC, hF k hk, mul_zero]
  have hs : Summable fun k : ℤ => 𝓕 (logProfile w Z J p) k :=
    summable_of_ne_finset_zero (s := {0}) (fun k hk => hz k (by simpa using hk))
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (logProfile_continuous hw hd hZ) (by norm_num : (1 : ℝ) < 2)
    (logProfile_decay hw hd hZ hJ hp) hs, tsum_eq_single 0 (fun k hk => by rw [hz k hk, zero_mul]),
    fourier_zero, mul_one, Int.cast_zero, fourier_logProfile hw hd hZ hJ hp hC]
  simp [parameter]

/-- Vanishing of the nonzero integer harmonics implies an exact power law at every `t > 0`. -/
theorem profile_power_law [Countable ι] (hw : Summable fun i => ‖w i‖) (hd : 0 < d)
    (hZ : ∀ i, d ≤ (Z i).re) (hJ : 0 < J) (hp : 0 < p) (hC : 0 < C)
    (hF : ∀ k : ℤ, k ≠ 0 → harmonic w Z J p C k = 0) (ht : 0 < t) :
    profile w Z J p t =
      Complex.Gamma J / p * (C : ℂ) ^ (-(J : ℂ)) * harmonic w Z J p C 0 * ↑(t ^ (-J)) := by
  rw [← logProfile_periodization hw hd hZ hJ hp hC hF (Real.log t / p),
    ← (Equiv.neg ℤ).tsum_eq (fun q => logProfile w Z J p (Real.log t / p + q))]
  simp only [Equiv.neg_apply, logProfile_translate w Z J hp ht, tsum_mul_left]
  rw [profile, (summable_scaleTerm hw hd hZ hJ hp ht).of_norm.tsum_prod,
    Real.rpow_neg ht.le, Complex.ofReal_inv, mul_comm (↑(t ^ J) : ℂ), mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht J).ne'), mul_one]

/-! ## Integer sites and the normalization of the return profile -/

/-- Signed integers with exponent zero in the radix decomposition. -/
abbrev Sites (b : ℤ) := {m : ℤ // ¬ b ∣ m}

variable {b : ℤ}

def siteWeight (m : Sites b) : ℂ := ((1 / (m.val : ℝ) ^ 2 : ℝ) : ℂ)

theorem summable_siteWeight (b : ℤ) : Summable fun m : Sites b => ‖siteWeight m‖ := by
  have h := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))).subtype
    {m : ℤ | ¬ b ∣ m}
  refine h.congr fun m => ?_
  rw [siteWeight, Complex.norm_of_nonneg (by positivity)]
  rfl

/-- The logarithmic period in Section 5. -/
def step (b : ℤ) (J : ℝ) := 2 * Real.log (b : ℝ) / J

/-- The decay ratio between successive scales. -/
def rho (b : ℤ) (J : ℝ) := rexp (-step b J)

/-- The prescribed real normalization constant for the complex rates. -/
def uniformValue (b : ℤ) (J : ℝ) := (1 - rho b J)⁻¹ + 1 / ((b : ℝ) - 1)

lemma step_pos (hb : 1 < b) (hJ : 0 < J) : 0 < step b J :=
  div_pos (mul_pos two_pos (Real.log_pos (by exact_mod_cast hb))) hJ

lemma uniformValue_pos (hb : 1 < b) (hJ : 0 < J) : 0 < uniformValue b J := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
  have hr : rho b J < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (step_pos hb hJ))
  exact add_pos (inv_pos.mpr (sub_pos.mpr hr)) (one_div_pos.mpr (sub_pos.mpr hb'))

/-- Individual term of the series (D), parametrized by `x = b^q m`. -/
def Dterm (Z : Sites b → ℂ) (J t : ℝ) (qm : ℤ × Sites b) : ℂ :=
  ((1 / ((b : ℝ) ^ qm.1 * (qm.2.val : ℝ)) ^ 2 : ℝ) : ℂ) *
    cexp (-(t * (↑(rho b J ^ qm.1) : ℂ) * Z qm.2))

def D (Z : Sites b → ℂ) (J t : ℝ) : ℂ :=
  ∑' qm, Dterm Z J t qm

/-- Direct definition of the site's principal logarithmic displacement. -/
def displacement (Z : Sites b → ℂ) (J : ℝ) (m : Sites b) : ℂ :=
  (↑(step b J) : ℂ)⁻¹ * Complex.log (Z m / uniformValue b J)

/-- The harmonic sum (F) on signed integer representatives. -/
def F (Z : Sites b → ℂ) (J : ℝ) (k : ℤ) : ℂ :=
  ∑' m, siteWeight m *
    cexp ((-↑(2 * Real.log (b : ℝ)) + 2 * π * I * k) * displacement Z J m)

private lemma site_phase (Z : Sites b → ℂ) (hJ : 0 < J) (k : ℤ) (m : Sites b) :
    cexp ((-↑(2 * Real.log (b : ℝ)) + 2 * π * I * k) * displacement Z J m) =
      phase J (step b J) (uniformValue b J) k (Z m) := by
  have hstep : J * step b J = 2 * Real.log (b : ℝ) :=
    mul_div_cancel₀ _ hJ.ne'
  rw [phase, hstep, displacement]
  push_cast
  congr 1
  ring

private lemma site_scaleTerm (Z : Sites b → ℂ) (hb : 1 < b) (hJ : 0 < J) (t : ℝ) :
    Dterm Z J t = scaleTerm siteWeight Z J (step b J) t := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  funext qm
  rcases qm with ⟨q,m⟩
  have hweight : rexp (J * (-step b J * q)) = ((b : ℝ) ^ q : ℝ)⁻¹ ^ 2 := by
    rw [← Real.exp_log (zpow_pos hb' q), ← Real.exp_neg, ← Real.exp_nat_mul,
      Real.log_zpow]
    unfold step
    congr 1
    push_cast
    field_simp
  have hrho : rho b J ^ q = rexp (-step b J * q) := by
    rw [Real.exp_mul, Real.rpow_intCast, rho]
  simp only [Dterm, scaleTerm, siteWeight, hweight, hrho]
  push_cast
  ring_nf

variable {Z₀ : Sites b → ℂ}

/-- The direct return sum converges absolutely. -/
theorem summable_Dterm (hb : 1 < b) (hJ : 0 < J) (hd : 0 < d)
    (hZ : ∀ m, d ≤ (Z₀ m).re) (ht : 0 < t) :
    Summable fun qm => ‖Dterm Z₀ J t qm‖ := by
  rw [site_scaleTerm Z₀ hb hJ]
  exact summable_scaleTerm (summable_siteWeight b) hd hZ hJ (step_pos hb hJ) ht

/-- The phase sum converges absolutely for each integer harmonic. -/
theorem summable_F (hb : 1 < b) (hJ : 0 < J) (hd : 0 < d)
    (hZ : ∀ m, d ≤ (Z₀ m).re) (k : ℤ) :
    Summable fun m => ‖siteWeight m *
      cexp ((-↑(2 * Real.log (b : ℝ)) + 2 * π * I * k) * displacement Z₀ J m)‖ := by
  letI : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal
  simp only [site_phase Z₀ hJ k]
  exact (summable_harmonic (summable_siteWeight b) hd hZ hJ (step_pos hb hJ)
    (uniformValue_pos hb hJ) k).norm

private lemma F_eq_harmonic (Z : Sites b → ℂ) (hJ : 0 < J) (k : ℤ) :
    F Z J k = harmonic siteWeight Z J (step b J) (uniformValue b J) k := by
  simp only [F, site_phase Z hJ k, harmonic]

/-- The scale-independent coefficient of the power law. -/
def coefficient (b : ℤ) (J lam : ℝ) : ℝ :=
  Real.Gamma J / step b J * uniformValue b J ^ (-J) * lam

/-- Discrete Mellin implication from Section 5. The constant mode fixes the coefficient. -/
theorem D_power_law (hb : 1 < b) (hJ : 0 < J) (hd : 0 < d) (hZ : ∀ m, d ≤ (Z₀ m).re)
    {lam : ℝ} (hzero : F Z₀ J 0 = lam)
    (hF : ∀ k : ℤ, k ≠ 0 → F Z₀ J k = 0) (ht : 0 < t) :
    D Z₀ J t = ↑(coefficient b J lam * t ^ (-J)) := by
  have hC := uniformValue_pos hb hJ
  have hne : ∀ k : ℤ, k ≠ 0 →
      harmonic siteWeight Z₀ J (step b J) (uniformValue b J) k = 0 :=
    fun k hk => (F_eq_harmonic Z₀ hJ k).symm.trans (hF k hk)
  have h₀ := (F_eq_harmonic Z₀ hJ 0).symm.trans hzero
  rw [Int.cast_zero] at h₀
  unfold D
  rw [site_scaleTerm Z₀ hb hJ, ← profile,
    profile_power_law (summable_siteWeight b) hd hZ hJ (step_pos hb hJ) hC hne ht, h₀,
    coefficient, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.Gamma_ofReal, Complex.ofReal_cpow hC.le, Complex.ofReal_neg]

theorem coefficient_pos (hb : 1 < b) (hJ : 0 < J) {lam : ℝ} (hLam : 0 < lam) :
    0 < coefficient b J lam :=
  mul_pos (mul_pos (div_pos (Real.Gamma_pos_of_pos hJ) (step_pos hb hJ))
    (Real.rpow_pos_of_pos (uniformValue_pos hb hJ) _)) hLam

/-- The special case of the Section 5 identity with a zero constant mode. -/
theorem D_zero (hb : 1 < b) (hJ : 0 < J) (hd : 0 < d) (hZ : ∀ m, d ≤ (Z₀ m).re)
    (hF : ∀ k : ℤ, F Z₀ J k = 0) (ht : 0 < t) : D Z₀ J t = 0 := by
  simpa [coefficient] using D_power_law hb hJ hd hZ (lam := 0) (by simp [hF])
    (fun k _ => hF k) ht

/-! ## Reflection symmetry and positive frequencies -/

open scoped ComplexConjugate

/-- Site reflection preserves the condition that the radix does not divide the site. -/
def reflect (b : ℤ) : Sites b ≃ Sites b where
  toFun m := ⟨-m.val, fun h => m.property (dvd_neg.mp h)⟩
  invFun m := ⟨-m.val, fun h => m.property (dvd_neg.mp h)⟩
  left_inv m := by ext; simp
  right_inv m := by ext; simp

theorem displacement_reflect (hb : 1 < b) (hJ : 0 < J) (hZ : ∀ m, 0 < (Z₀ m).re)
    (hsym : ∀ m, Z₀ (reflect b m) = conj (Z₀ m)) (m : Sites b) :
    displacement Z₀ J (reflect b m) = conj (displacement Z₀ J m) := by
  have harg : (Z₀ m / uniformValue b J).arg ≠ π := by
    apply Complex.slitPlane_arg_ne_pi
    apply Or.inl
    rw [Complex.div_ofReal_re]
    exact div_pos (hZ m) (uniformValue_pos hb hJ)
  rw [displacement, hsym, displacement, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.log_conj _ harg, map_div₀, Complex.conj_ofReal]

/-- Positive real parts and reflected rates give conjugate harmonics. -/
theorem F_reflect (hb : 1 < b) (hJ : 0 < J) (hZ : ∀ m, 0 < (Z₀ m).re)
    (hsym : ∀ m, Z₀ (reflect b m) = conj (Z₀ m)) (k : ℤ) :
    F Z₀ J (-k) = conj (F Z₀ J k) := by
  unfold F
  rw [← (reflect b).tsum_eq, Complex.conj_tsum]
  refine tsum_congr fun m => ?_
  have hw : siteWeight (reflect b m) = conj (siteWeight m) := by
    simp [siteWeight, reflect]
  rw [map_mul, ← Complex.exp_conj, hw, displacement_reflect hb hJ hZ hsym, map_mul]
  have h2 : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  simp [h2]

/-- For conjugate rates only the strictly positive oscillatory frequencies need be solved. -/
theorem D_power_law_of_positive_modes (hb : 1 < b) (hJ : 0 < J)
    (hd : 0 < d) (hZ : ∀ m, d ≤ (Z₀ m).re)
    (hsym : ∀ m, Z₀ (reflect b m) = conj (Z₀ m)) {lam : ℝ}
    (hzero : F Z₀ J 0 = lam) (hF : ∀ k : ℤ, 0 < k → F Z₀ J k = 0) (ht : 0 < t) :
    D Z₀ J t = ↑(coefficient b J lam * t ^ (-J)) := by
  refine D_power_law hb hJ hd hZ hzero ?_ ht
  intro k hk
  rcases hk.lt_or_gt with hn | hp
  · have h := F_reflect hb hJ (fun m => hd.trans_le (hZ m)) hsym (-k)
    rw [neg_neg, hF (-k) (by omega), map_zero] at h
    exact h
  · exact hF _ hp

theorem base_five_bound : 0 < 1 - Real.cos (2 * π / 5) := by
  apply sub_pos.mpr
  rw [← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by positivity)

/-! ## Base-five rates obtained from a probability law

The integer `u n x` represents the residue of a unit at depth `n+1`. The bounds use
only the first residue and the measurability of the representatives.
-/

section Five

private lemma cos_fifth_bound {a : ℤ} (ha : ¬ 5 ∣ a) :
    Real.cos (2 * π * a / 5) ≤ Real.cos (2 * π / 5) := by
  have hmod : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hcast : ((a % 5 : ℤ) : ℝ) + 5 * ((a / 5 : ℤ) : ℝ) = a := by
    exact_mod_cast Int.emod_add_mul_ediv a 5
  have hπ := Real.pi_pos
  have h₂ : Real.cos (2 * π * 2 / 5) ≤ Real.cos (2 * π / 5) :=
    (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)).le
  rw [show 2 * π * a / 5 = 2 * π * (↑(a % 5) : ℝ) / 5 + ↑(a / 5) * (2 * π) by
    linear_combination (-2 * π / 5) * hcast, Real.cos_add_int_mul_two_pi]
  rcases hmod with h|h|h|h <;> rw [h] <;> push_cast
  · simp
  · exact h₂
  · rw [show 2 * π * 3 / 5 = 2 * π - 2 * π * 2 / 5 by ring, Real.cos_two_pi_sub]
    exact h₂
  · rw [show 2 * π * 4 / 5 = 2 * π - 2 * π / 5 by ring, Real.cos_two_pi_sub]

/-- The character at depth `n + 1` on an integer representative `a`. -/
def character (n : ℕ) (m : Sites 5) (a : ℤ) : ℂ :=
  cexp (((2 * π * ↑(m.val * a) / 5 ^ (n + 1) : ℝ) : ℂ) * I)

private lemma character_norm (n : ℕ) (m : Sites 5) (a : ℤ) : ‖character n m a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma character_reflect (n : ℕ) (m : Sites 5) (a : ℤ) :
    character n (reflect 5 m) a = conj (character n m a) := by
  rw [character, character, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  change cexp (↑(2 * π * ↑(-m.val * a) / 5 ^ (n + 1) : ℝ) * I) = _
  rw [neg_mul, Int.cast_neg, mul_neg, neg_div, Complex.ofReal_neg, neg_mul, mul_neg]

private lemma character_first_bound (m : Sites 5) {a : ℤ} (ha : ¬ 5 ∣ a) :
    (character 0 m a).re ≤ Real.cos (2 * π / 5) := by
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_five
  have hn : ¬ 5 ∣ m.val * a := by
    intro h
    exact (hp.dvd_or_dvd h).elim m.property ha
  rw [character, Complex.exp_ofReal_mul_I_re, zero_add, pow_one]
  exact cos_fifth_bound hn

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  (u : ℕ → X → ℤ)

/-- One level of the character series, indexed from zero. -/
def rateLevel (J : ℝ) (m : Sites 5) (n : ℕ) : ℂ :=
  (↑(rho 5 J ^ n) : ℂ) * ∫ x, 1 - character n m (u n x) ∂μ

/-- The rates `Z(m)` from equation (4.1) for base five. -/
def rate (J : ℝ) (m : Sites 5) : ℂ := ∑' n, rateLevel μ u J m n

omit [MeasurableSpace X] in
private lemma level_bound (m : Sites 5) (n : ℕ) (x : X) :
    ‖1 - character n m (u n x)‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq (by rw [norm_one, character_norm, one_add_one_eq_two])

theorem summable_rateLevel (hJ : 0 < J) (m : Sites 5) :
    Summable fun n => ‖rateLevel μ u J m n‖ := by
  have hr : 0 < rho 5 J := Real.exp_pos _
  have hu : rho 5 J < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (step_pos (by decide) hJ))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one hr.le hu).mul_right 2)
  intro n
  rw [rateLevel, norm_mul, Complex.norm_of_nonneg (pow_nonneg hr.le _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (Eventually.of_forall (level_bound u m n))

private lemma level_integrable (hu : ∀ n, Measurable (u n)) (m : Sites 5) (n : ℕ) :
    Integrable (fun x => 1 - character n m (u n x)) μ := by
  have hm := (measurable_of_countable (fun a => 1 - character n m a)).comp (hu n)
  exact Integrable.of_bound hm.aestronglyMeasurable 2
    (Eventually.of_forall (level_bound u m n))

private lemma level_real (hu : ∀ n, Measurable (u n)) (J : ℝ) (m : Sites 5) (n : ℕ) :
    (rateLevel μ u J m n).re = rho 5 J ^ n * ∫ x, (1 - character n m (u n x)).re ∂μ := by
  rw [rateLevel, Complex.re_ofReal_mul]
  congr 1
  exact (integral_re (level_integrable μ u hu m n)).symm

/-- The first depth alone gives a uniform strictly positive lower bound on the real part. -/
theorem rate_lower_bound (hu : ∀ n, Measurable (u n)) (hu₀ : ∀ᵐ x ∂μ, ¬ 5 ∣ u 0 x)
    (hJ : 0 < J) (m : Sites 5) :
    1 - Real.cos (2 * π / 5) ≤ (rate μ u J m).re := by
  have hs := (summable_rateLevel μ u hJ m).of_norm
  have hn : ∀ n, 0 ≤ (rateLevel μ u J m n).re := by
    intro n
    rw [level_real μ u hu]
    refine mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (integral_nonneg ?_)
    intro x
    change 0 ≤ (1 - character n m (u n x)).re
    rw [Complex.sub_re, Complex.one_re]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (character_norm _ _ _))
  rw [rate, Complex.re_tsum hs]
  refine le_trans ?_ ((Complex.reCLM.summable hs).le_tsum 0 (fun n _ => hn n))
  change 1 - Real.cos (2 * π / 5) ≤ (rateLevel μ u J m 0).re
  rw [level_real μ u hu, pow_zero, one_mul]
  have hi : Integrable (fun x => (1 - character 0 m (u 0 x)).re) μ :=
    (level_integrable μ u hu m 0).re
  have hl : ∀ᵐ x ∂μ, 1 - Real.cos (2 * π / 5) ≤ (1 - character 0 m (u 0 x)).re := by
    filter_upwards [hu₀] with x hx
    rw [Complex.sub_re, Complex.one_re]
    exact sub_le_sub_left (character_first_bound m hx) _
  simpa using integral_mono_ae (integrable_const (1 - Real.cos (2 * π / 5))) hi hl

omit [IsProbabilityMeasure μ] in
/-- The rate at the reflected integer is the complex conjugate of the original rate. -/
theorem rate_reflect (J : ℝ) (m : Sites 5) :
    rate μ u J (reflect 5 m) = conj (rate μ u J m) := by
  rw [rate, rate, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [rateLevel, rateLevel, map_mul, Complex.conj_ofReal]
  congr 1
  erw [← integral_conj]
  simp only [map_sub, map_one, character_reflect]
  rfl

/-- Discrete Mellin identity for the return profile of a base-five law. -/
theorem D_power_law_of_probability (hu : ∀ n, Measurable (u n)) (hu₀ : ∀ᵐ x ∂μ, ¬ 5 ∣ u 0 x)
    (hJ : 0 < J) {lam : ℝ} (hzero : F (rate μ u J) J 0 = lam)
    (hF : ∀ k : ℤ, 0 < k → F (rate μ u J) J k = 0) (ht : 0 < t) :
    D (rate μ u J) J t = ↑(coefficient 5 J lam * t ^ (-J)) :=
  D_power_law_of_positive_modes (by decide) hJ base_five_bound
    (rate_lower_bound μ u hu hu₀ hJ) (rate_reflect μ u J) hzero hF ht

end Five

/-! ## Reindexing by rational sites -/

/-- The nonzero elements of the localization ℤ[1/5], represented as rationals. -/
abbrev ReturnSite := {x : ℚ // x ≠ 0 ∧ ∃ n : ℕ, ∃ a : ℤ, x = a / (5 : ℚ) ^ n}

/-- The location of the signed site at a given scale. -/
def locate (qm : ℤ × Sites 5) : ReturnSite := by
  refine ⟨(5 : ℚ) ^ qm.1 * qm.2.val, ?_, ?_⟩
  · have hm : qm.2.val ≠ 0 := fun h => qm.2.property (h.symm ▸ dvd_zero _)
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Int.cast_ne_zero.mpr hm)
  · refine ⟨(-qm.1).toNat, 5 ^ qm.1.toNat * qm.2.val, ?_⟩
    have he : qm.1 = (qm.1.toNat : ℤ) - ((-qm.1).toNat : ℤ) := by omega
    conv_lhs => rw [he, zpow_sub₀ (by norm_num : (5 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
    push_cast
    ring

private lemma locate_lt_absurd {q r : ℤ} {m n : Sites 5} (hlt : q < r)
    (he : (5 : ℚ) ^ q * m.val = (5 : ℚ) ^ r * n.val) : False := by
  have hq : r = q + ((r - q).toNat : ℤ) := by omega
  rw [hq, zpow_add₀ (by norm_num : (5 : ℚ) ≠ 0), zpow_natCast, mul_assoc] at he
  have he' := mul_left_cancel₀ (zpow_ne_zero q (by norm_num : (5 : ℚ) ≠ 0)) he
  have hcast : m.val = 5 ^ (r - q).toNat * n.val := by exact_mod_cast he'
  apply m.property
  rw [hcast]
  exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega : (r - q).toNat ≠ 0)) _

theorem locate_bijective : Function.Bijective locate := by
  constructor
  · rintro ⟨q,m⟩ ⟨r,n⟩ h
    have he : (5 : ℚ) ^ q * m.val = (5 : ℚ) ^ r * n.val := congrArg Subtype.val h
    rcases lt_trichotomy q r with hlt | hqr | hgt
    · exact False.elim (locate_lt_absurd hlt he)
    · subst r
      have hm := mul_left_cancel₀ (zpow_ne_zero q (by norm_num : (5 : ℚ) ≠ 0)) he
      exact Prod.ext rfl (Subtype.ext (Rat.intCast_inj.mp hm))
    · exact False.elim (locate_lt_absurd hgt he.symm)
  · rintro ⟨x, hx, n, a, rfl⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨m, he, hm⟩ := (Int.finiteMultiplicity_iff.mpr
      ⟨(by decide : (5 : ℤ).natAbs ≠ 1), ha⟩).exists_eq_pow_mul_and_not_dvd
    refine ⟨(↑(multiplicity 5 a) - (n : ℤ), ⟨m,hm⟩), Subtype.ext ?_⟩
    change (5 : ℚ) ^ (↑(multiplicity 5 a) - (n : ℤ)) * m = a / (5 : ℚ) ^ n
    rw [zpow_sub₀ (by norm_num : (5 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
    conv_rhs => rw [he, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring

def locations : (ℤ × Sites 5) ≃ ReturnSite := Equiv.ofBijective locate locate_bijective

/-- The exponent on the localized lattice, using its unique scale and site. -/
def Psi (Z : Sites 5 → ℂ) (J : ℝ) (x : ReturnSite) : ℂ :=
  (↑(rho 5 J ^ (locations.symm x).1) : ℂ) * Z (locations.symm x).2

lemma Psi_locations (Z : Sites 5 → ℂ) (J : ℝ) (qm : ℤ × Sites 5) :
    Psi Z J (locations qm) = (↑(rho 5 J ^ qm.1) : ℂ) * Z qm.2 := by
  rw [Psi, Equiv.symm_apply_apply]

/-- The summand `x⁻² exp(-t Ψ(x))` in (D). -/
def returnTerm (Z : Sites 5 → ℂ) (J t : ℝ) (x : ReturnSite) : ℂ :=
  (1 / ((x.val : ℝ) : ℂ) ^ 2) * cexp (-(t * Psi Z J x))

lemma returnTerm_locations (Z : Sites 5 → ℂ) (J t : ℝ) (qm : ℤ × Sites 5) :
    returnTerm Z J t (locations qm) = Dterm Z J t qm := by
  have hx : (locations qm).val = (5 : ℚ) ^ qm.1 * qm.2.val := rfl
  rw [returnTerm, Psi_locations, hx, ← mul_assoc, Dterm]
  push_cast
  rfl

lemma rational_reindex (Z : Sites 5 → ℂ) (J t : ℝ) :
    ∑' x, returnTerm Z J t x = D Z J t := by
  unfold D
  rw [← locations.tsum_eq (returnTerm Z J t)]
  exact tsum_congr (returnTerm_locations Z J t)

lemma rational_reindex_summable (Z : Sites 5 → ℂ) (J t : ℝ)
    (h : Summable fun qm => ‖Dterm Z J t qm‖) :
    Summable fun x => ‖returnTerm Z J t x‖ := by
  rw [← locations.summable_iff]
  simpa only [Function.comp_def, returnTerm_locations] using h

/-! ## Specialization to the Borel unit group of the 5-adic integers -/

open scoped Padic

section PadicLaw
scoped instance primeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
abbrev Units₅ := (ℤ_[5])ˣ
scoped instance measurableUnitsFive : MeasurableSpace Units₅ := borel _
scoped instance borelUnitsFive : BorelSpace Units₅ := ⟨rfl⟩

def representative (n : ℕ) (u : Units₅) : ℤ := (PadicInt.toZModPow (n + 1) u.val).val

lemma representative_measurable (n : ℕ) : Measurable (representative n) := by
  let f : ℤ_[5] → ℤ := fun x => (PadicInt.toZModPow (n + 1) x).val
  have hc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    refine (continuousAt_const (y := f x)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x
      (show 0 < (5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) by positivity)] with y hy
    have h : PadicInt.toZModPow (n + 1) y = PadicInt.toZModPow (n + 1) x := by
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hy).le
    simp only [f, h]
  exact (hc.comp Units.continuous_val).measurable

lemma first_representative_unit (u : Units₅) : ¬ 5 ∣ representative 0 u := by
  letI : Fact (1 < (5 : ℕ) ^ (0 + 1)) := ⟨by decide⟩
  let z : ZMod (5 ^ (0 + 1)) := PadicInt.toZModPow (0 + 1) u.val
  have hn : z ≠ 0 := (u.isUnit.map (PadicInt.toZModPow (0 + 1))).ne_zero
  intro h
  have hz : ((representative 0 u : ℤ) : ZMod (5 ^ (0 + 1))) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by norm_num; exact h)
  rw [representative, Int.cast_natCast, ZMod.natCast_zmod_val] at hz
  exact hn hz

/-- Character computed using the canonical least nonnegative representative. -/
def chi (d : ℕ) (x : ℤ_[5]) : ℂ :=
  cexp (↑(2 * π * (PadicInt.toZModPow d x).val / 5 ^ d : ℝ) * I)

private lemma exp_ratio_mod (N : ℕ) [NeZero N] (a : ℤ) :
    cexp (↑(2 * π * a / N : ℝ) * I) =
      cexp (↑(2 * π * (↑(a % N) : ℝ) / N : ℝ) * I) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hc : (↑(a % N) : ℝ) + N * (↑(a / N) : ℝ) = a := by
    exact_mod_cast Int.emod_add_mul_ediv a N
  have h : 2 * π * a / (N : ℝ) =
      2 * π * (↑(a % N) : ℝ) / N + (↑(a / N) : ℝ) * (2 * π) := by
    field_simp
    linear_combination -hc
  rw [h, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul _ (2 * π),
    Complex.ofReal_intCast, mul_assoc (↑(a / N) : ℂ) _ I, Complex.ofReal_mul 2 π, Complex.ofReal_ofNat,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma character_eq_chi (n : ℕ) (m : Sites 5) (u : Units₅) :
    character n m (representative n u) = chi (n + 1) ((m.val : ℤ_[5]) * u.val) := by
  have he : (↑((PadicInt.toZModPow (n + 1) ((m.val : ℤ_[5]) * u.val)).val) : ℤ) =
      (m.val * representative n u) % ↑((5 : ℕ) ^ (n + 1)) := by
    rw [← ZMod.val_intCast, Int.cast_mul, representative, Int.cast_natCast,
      ZMod.natCast_zmod_val, map_mul, map_intCast]
  have h := exp_ratio_mod (5 ^ (n + 1)) (m.val * representative n u)
  rw [← he, Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast] at h
  exact h

/-- The rate in Section 4, computed with least nonnegative residues on the unit group. -/
def padicZ (η : Measure Units₅) (J : ℝ) (m : Sites 5) : ℂ :=
  ∑' n : ℕ, (↑(rho 5 J ^ n) : ℂ) *
    ∫ u, 1 - chi (n + 1) ((m.val : ℤ_[5]) * u.val) ∂η

variable (η : Measure Units₅)

lemma padicZ_eq_rate (J : ℝ) : padicZ η J = rate η representative J := by
  funext m
  simp only [padicZ, rate, rateLevel, character_eq_chi]

theorem padicZ_reflect (J : ℝ) (m : Sites 5) :
    padicZ η J (reflect 5 m) = conj (padicZ η J m) := by
  rw [padicZ_eq_rate, rate_reflect]

variable [IsProbabilityMeasure η]

theorem summable_padicZ (hJ : 0 < J) (m : Sites 5) :
    Summable fun n : ℕ => ‖(↑(rho 5 J ^ n) : ℂ) *
      ∫ u, 1 - chi (n + 1) ((m.val : ℤ_[5]) * u.val) ∂η‖ := by
  simpa only [rateLevel, character_eq_chi] using summable_rateLevel η representative hJ m

theorem padicZ_lower_bound (hJ : 0 < J) (m : Sites 5) :
    1 - Real.cos (2 * π / 5) ≤ (padicZ η J m).re := by
  rw [padicZ_eq_rate]
  exact rate_lower_bound η representative representative_measurable
    (Eventually.of_forall first_representative_unit) hJ m

theorem summable_padicD (hJ : 0 < J) (ht : 0 < t) :
    Summable fun qm => ‖Dterm (padicZ η J) J t qm‖ :=
  summable_Dterm (by decide) hJ base_five_bound (padicZ_lower_bound η hJ) ht

theorem padicF_reflect (hJ : 0 < J) (k : ℤ) :
    F (padicZ η J) J (-k) = conj (F (padicZ η J) J k) :=
  F_reflect (by decide) hJ (fun m => base_five_bound.trans_le (padicZ_lower_bound η hJ m))
    (padicZ_reflect η J) k

/-- The discrete harmonic step on the full 5-adic unit group, with the profile coefficient. -/
theorem padicD_power_law (hJ : 0 < J) {lam : ℝ}
    (hzero : F (padicZ η J) J 0 = lam)
    (hF : ∀ k : ℤ, k ≠ 0 → F (padicZ η J) J k = 0) (ht : 0 < t) :
    D (padicZ η J) J t = ↑(coefficient 5 J lam * t ^ (-J)) :=
  D_power_law (by decide) hJ base_five_bound (padicZ_lower_bound η hJ) hzero hF ht

theorem padicD_zero (hJ : 0 < J) (hF : ∀ k : ℤ, F (padicZ η J) J k = 0)
    (ht : 0 < t) : D (padicZ η J) J t = 0 :=
  D_zero (by decide) hJ base_five_bound (padicZ_lower_bound η hJ) hF ht

theorem padicF_zero_real (hJ : 0 < J) :
    F (padicZ η J) J 0 = ↑(F (padicZ η J) J 0).re := by
  have h := padicF_reflect η hJ 0
  rw [neg_zero] at h
  obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.mp h.symm
  rw [ha, Complex.ofReal_re]

/-- Absolute convergence on ℤ[1/5] excluding the origin. -/
theorem summable_returnTerm (hJ : 0 < J) (ht : 0 < t) :
    Summable fun x => ‖returnTerm (padicZ η J) J t x‖ :=
  rational_reindex_summable _ _ _ (summable_padicD η hJ ht)

/-- The power law for the literal sum over nonzero localized points. -/
theorem return_power_law (hJ : 0 < J) {lam : ℝ}
    (hzero : F (padicZ η J) J 0 = lam)
    (hF : ∀ k : ℤ, k ≠ 0 → F (padicZ η J) J k = 0) (ht : 0 < t) :
    ∑' x, returnTerm (padicZ η J) J t x = ↑(coefficient 5 J lam * t ^ (-J)) :=
  (rational_reindex _ _ _).trans (padicD_power_law η hJ hzero hF ht)

/-- Vanishing of nonconstant modes determines the profile with its intrinsic real coefficient. -/
theorem return_power_law_of_nonzero_modes (hJ : 0 < J)
    (hF : ∀ k : ℤ, k ≠ 0 → F (padicZ η J) J k = 0) (ht : 0 < t) :
    ∑' x, returnTerm (padicZ η J) J t x =
      ↑(coefficient 5 J (F (padicZ η J) J 0).re * t ^ (-J)) :=
  return_power_law η hJ (padicF_zero_real η hJ) hF ht

end PadicLaw

/-! ## The Fourier coefficient before imposing harmonic cancellation -/

/-- The return series in unit-period logarithmic coordinates. -/
def periodicProfile (Z : Sites b → ℂ) (J x : ℝ) : ℂ :=
  (↑(rexp (J * (step b J * x))) : ℂ) * D Z J (rexp (step b J * x))

private def scaleMap (J : ℝ) (hd : 0 < d)
    (hZ : ∀ m, d ≤ (Z₀ m).re) : C(ℝ, ℂ) :=
  ⟨logProfile siteWeight Z₀ J (step b J), logProfile_continuous (summable_siteWeight b) hd hZ⟩

private lemma scaleMap_summable (hb : 1 < b) (hJ : 0 < J) (hd : 0 < d)
    (hZ : ∀ m, d ≤ (Z₀ m).re) (K : Compacts ℝ) :
    Summable fun n : ℤ => ‖((scaleMap J hd hZ).comp (ContinuousMap.addRight n)).restrict K‖ :=
  summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    ((isBigO_norm_restrict_cocompact _ two_pos (logProfile_decay (summable_siteWeight b)
      hd hZ hJ (step_pos hb hJ)) K).comp_tendsto Int.tendsto_coe_cofinite)

private lemma periodicProfile_series (hb : 1 < b) (hJ : 0 < J) (hd : 0 < d)
    (hZ : ∀ m, d ≤ (Z₀ m).re) :
    periodicProfile Z₀ J =
      ⇑(∑' n : ℤ, (scaleMap J hd hZ).comp (ContinuousMap.addRight n)) := by
  funext x
  have hp := step_pos hb hJ
  let y := step b J * x
  have ht := Real.exp_pos y
  rw [← ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm
    (scaleMap_summable hb hJ hd hZ))]
  change _ = ∑' n : ℤ, logProfile siteWeight Z₀ J (step b J) (x + n)
  rw [← (Equiv.neg ℤ).tsum_eq (fun n => logProfile siteWeight Z₀ J (step b J) (x + n))]
  have htr (q : ℤ) := logProfile_translate siteWeight Z₀ J hp ht q
  have ht' : Real.log (rexp y) / step b J = x := by
    rw [Real.log_exp, show y = step b J * x by rfl, mul_div_cancel_left₀ _ hp.ne']
  simp only [Equiv.neg_apply, ht' ▸ htr, tsum_mul_left]
  rw [periodicProfile, D, site_scaleTerm Z₀ hb hJ,
    (summable_scaleTerm (summable_siteWeight b) hd hZ hJ hp ht).of_norm.tsum_prod,
    Real.rpow_def_of_pos ht, Real.log_exp, mul_comm y J]

theorem periodicProfile_continuous (hb : 1 < b) (hJ : 0 < J) (hd : 0 < d)
    (hZ : ∀ m, d ≤ (Z₀ m).re) : Continuous (periodicProfile Z₀ J) := by
  rw [periodicProfile_series hb hJ hd hZ]
  exact ContinuousMap.continuous _

theorem periodicProfile_periodic (hb : 1 < b) (hJ : 0 < J) (hd : 0 < d)
    (hZ : ∀ m, d ≤ (Z₀ m).re) : Function.Periodic (periodicProfile Z₀ J) 1 := by
  rw [periodicProfile_series hb hJ hd hZ]
  simpa only [zsmul_one] using (scaleMap J hd hZ).periodic_tsum_comp_add_zsmul 1

/-- The normalized Fourier coefficient of the log-periodic return series for every integer k. -/
theorem periodicProfile_coeff (hb : 1 < b) (hJ : 0 < J) (hd : 0 < d)
    (hZ : ∀ m, d ≤ (Z₀ m).re) (k : ℤ) :
    (∫ x : ℝ in (0 : ℝ)..1,
      cexp (2 * π * I * (-k : ℂ) * x) * periodicProfile Z₀ J x) =
       Complex.Gamma (parameter J (step b J) k) / step b J *
         (↑(uniformValue b J) : ℂ) ^ (-parameter J (step b J) k) * F Z₀ J k := by
  have hf := Real.fourierCoeff_tsum_comp_add (scaleMap_summable hb hJ hd hZ) k
  erw [fourierCoeff_eq_intervalIntegral _ k 0, div_one, one_smul, zero_add] at hf
  simp only [fourier_coe_apply, Function.Periodic.lift_coe, zsmul_one, smul_eq_mul,
    Complex.ofReal_one, div_one, Int.cast_neg] at hf
  rw [periodicProfile_series hb hJ hd hZ, F_eq_harmonic Z₀ hJ k]
  refine hf.trans ?_
  exact fourier_logProfile (summable_siteWeight b) hd hZ hJ
    (step_pos hb hJ) (uniformValue_pos hb hJ) k

section PadicSeries

variable (η : Measure Units₅) [IsProbabilityMeasure η]

theorem Psi_re_pos (hJ : 0 < J) (x : ReturnSite) : 0 < (Psi (padicZ η J) J x).re := by
  rw [Psi, Complex.re_ofReal_mul]
  exact mul_pos (zpow_pos (Real.exp_pos _) _) (base_five_bound.trans_le (padicZ_lower_bound η hJ _))

lemma norm_returnTerm_antitone (hJ : 0 < J) (x : ReturnSite) :
    Antitone fun t => ‖returnTerm (padicZ η J) J t x‖ := by
  intro a b hab
  simp only [returnTerm, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]
  have hp := Psi_re_pos η hJ x
  gcongr

/-- The absolute series converges uniformly on each positive ray. -/
theorem uniform_return_abs (hJ : 0 < J) (ht : 0 < t) :
    TendstoUniformlyOn
      (fun S : Finset ReturnSite => fun s => ∑ x ∈ S, ‖returnTerm (padicZ η J) J s x‖)
      (fun s => ∑' x, ‖returnTerm (padicZ η J) J s x‖) atTop (Ici t) := by
  apply tendstoUniformlyOn_tsum (summable_returnTerm η hJ ht)
  intro x s hs
  rw [norm_norm]
  exact norm_returnTerm_antitone η hJ x hs

theorem uniform_return (hJ : 0 < J) (ht : 0 < t) :
    TendstoUniformlyOn
      (fun S : Finset ReturnSite => fun s => ∑ x ∈ S, returnTerm (padicZ η J) J s x)
      (fun s => ∑' x, returnTerm (padicZ η J) J s x) atTop (Ici t) :=
  tendstoUniformlyOn_tsum (summable_returnTerm η hJ ht)
    (fun x _ hs => norm_returnTerm_antitone η hJ x hs)

/-- The Fourier coefficient of the base-five return profile before any mode is prescribed. -/
theorem padicD_fourier_coeff (hJ : 0 < J) (k : ℤ) :
    (∫ x : ℝ in (0 : ℝ)..1,
      cexp (2 * π * I * (-k : ℂ) * x) * periodicProfile (padicZ η J) J x) =
       Complex.Gamma (parameter J (step 5 J) k) / step 5 J *
         (↑(uniformValue 5 J) : ℂ) ^ (-parameter J (step 5 J) k) * F (padicZ η J) J k :=
  periodicProfile_coeff (by decide) hJ base_five_bound (padicZ_lower_bound η hJ) k

private lemma pure_harmonic_integral {k : ℤ} (hk : k ≠ 0) (c : ℂ) :
    (∫ x : ℝ in (0 : ℝ)..1, cexp (2 * π * I * (-k : ℂ) * x) * c) = 0 := by
  have hc : 2 * (π : ℂ) * I * (-k : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hk))
  have hexp : cexp (2 * π * I * (-k : ℂ)) = 1 := by
    rw [mul_comm, ← Int.cast_neg, Complex.exp_int_mul_two_pi_mul_I]
  erw [intervalIntegral.integral_mul_const, integral_exp_mul_complex hc]
  rw [Complex.ofReal_one, mul_one, hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    sub_self, zero_div, zero_mul]

/-- The nonconstant harmonic equations are necessary and sufficient for an exact power law. -/
theorem return_power_law_iff (hJ : 0 < J) :
    (∃ c : ℝ, ∀ t : ℝ, 0 < t →
      ∑' x, returnTerm (padicZ η J) J t x = ↑(c * t ^ (-J))) ↔
      ∀ k : ℤ, k ≠ 0 → F (padicZ η J) J k = 0 := by
  constructor
  · rintro ⟨c, hc⟩ k hk
    have hper : periodicProfile (padicZ η J) J = fun _ => (c : ℂ) := by
      funext x
      rw [periodicProfile, ← rational_reindex, hc _ (Real.exp_pos _), ← Complex.ofReal_mul,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_neg, Real.exp_neg,
        mul_comm J, mul_left_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    have he := padicD_fourier_coeff η hJ k
    rw [hper, pure_harmonic_integral hk] at he
    have hΓ := Complex.Gamma_ne_zero_of_re_pos
      (s := parameter J (step 5 J) k) (by simpa using hJ)
    have hp := Complex.ofReal_ne_zero.mpr (step_pos (b := 5) (by decide) hJ).ne'
    have hC := Complex.ofReal_ne_zero.mpr (uniformValue_pos (b := 5) (by decide) hJ).ne'
    exact (mul_eq_zero.mp he.symm).resolve_left
      (mul_ne_zero (div_ne_zero hΓ hp) (Complex.cpow_ne_zero_iff.mpr (Or.inl hC)))
  · intro hF
    exact ⟨_, fun _ ht => return_power_law_of_nonzero_modes η hJ hF ht⟩

end PadicSeries

#print axioms gamma_laplace
#print axioms fourier_logProfile
#print axioms profile_power_law
#print axioms summable_Dterm
#print axioms summable_F
#print axioms D_power_law
#print axioms coefficient_pos
#print axioms D_power_law_of_positive_modes
#print axioms D_power_law_of_probability
#print axioms summable_padicZ
#print axioms padicZ_lower_bound
#print axioms summable_padicD
#print axioms padicF_reflect
#print axioms padicD_power_law
#print axioms padicD_zero
#print axioms locate_bijective
#print axioms summable_returnTerm
#print axioms return_power_law
#print axioms return_power_law_of_nonzero_modes

#print axioms periodicProfile_continuous
#print axioms periodicProfile_periodic
#print axioms padicD_fourier_coeff
#print axioms uniform_return_abs
#print axioms uniform_return
#print axioms return_power_law_iff

end AtomicMellin
