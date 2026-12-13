import Mellin
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Continuous Mellin correction of the base-five return profile

Theorem `weighted_eq_original` uses the real-frequency equation Q = 0 to recover
the original profile at every positive time. Theorem `weighted_power_law` combines
this identity with the discrete harmonic equations. Theorem
`weighted_power_law_near_zero` deduces the result on a single neighborhood of zero
from a uniform quadratic estimate on the samples.

The difference is a series of translated kernel differences. Its integral norms
are summable, and its Fourier transform is the normalized equation times the
explicit factor in `fourier_difference_Q`. Inversion applies pointwise because
the summed difference is continuous and its vanishing transform is integrable.
-/

open Set Real Complex MeasureTheory Filter TopologicalSpace
open scoped FourierTransform Topology
open AtomicMellin

noncomputable section
namespace ContinuousMellin

variable {J p c : ℝ}

/-- The frequency exponent for a logarithmic period of length p. -/
def s (J p ξ : ℝ) : ℂ := -((J * p : ℝ) : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I
def prefactor (J p ξ : ℝ) : ℂ := Complex.Gamma (parameter J p ξ) / p
def kernel (J p : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (↑(rexp (J * (p * x))) : ℂ) * cexp (-(z * ↑(rexp (p * x))))

lemma fourier_kernel (hJ : 0 < J) (hp : 0 < p) {z : ℂ} (hz : 0 < z.re) (ξ : ℝ) :
    𝓕 (kernel J p z) ξ = prefactor J p ξ * cexp (s J p ξ * (Complex.log z / p)) := by
  have hf := fourier_logProfile (w := fun _ : Unit => (1 : ℂ))
    (Z := fun _ => z) (hasSum_fintype _).summable hz (fun _ => le_refl _) hJ hp one_pos ξ
  unfold logProfile at hf
  unfold kernel
  simpa only [mixture, harmonic, phase, tsum_fintype, Fintype.sum_unique,
    one_mul, Complex.ofReal_one, Complex.one_cpow, mul_one, div_one, prefactor, s] using hf

lemma kernel_integrable (hJ : 0 < J) (hp : 0 < p) {z : ℂ} (hz : 0 < z.re) :
    Integrable (kernel J p z) := by
  have hn : 𝓕 (kernel J p z) 0 ≠ 0 := by
    rw [fourier_kernel hJ hp hz, prefactor]
    exact mul_ne_zero (div_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simpa using hJ))
      (Complex.ofReal_ne_zero.mpr hp.ne')) (Complex.exp_ne_zero _)
  rw [Real.fourier_real_eq_integral_exp_smul] at hn
  apply Integrable.of_integral_ne_zero
  simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] using hn

def envelope (J p c : ℝ) (x : ℝ) := ‖kernel J p c x‖ + ‖kernel (J+1) p c x‖

lemma envelope_integrable (hJ : 0 < J) (hp : 0 < p) (hc : 0 < c) :
    Integrable (envelope J p c) :=
  (kernel_integrable hJ hp (z := c) hc).norm.add
    (kernel_integrable (add_pos hJ one_pos) hp (z := c) hc).norm

lemma norm_kernel (J p : ℝ) (z : ℂ) (x : ℝ) :
    ‖kernel J p z x‖ = rexp (J * (p * x)) * rexp (-(z.re * rexp (p * x))) := by
  rw [kernel, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]

private lemma variation {A B : ℂ} (ha : c ≤ A.re) (hb : c ≤ B.re)
    (J p x : ℝ) : ‖kernel J p B x - kernel J p A x‖ ≤
      ‖B - A‖ * ‖kernel (J+1) p c x‖ := by
  let t := rexp (p * x)
  have ht : 0 < t := Real.exp_pos _
  have h : ∀ z : ℂ, c ≤ z.re → -(z * t) ∈ {z : ℂ | z.re ≤ -(c * t)} := by
    intro z hz
    simp only [mem_setOf_eq, Complex.neg_re, Complex.re_mul_ofReal]
    gcongr
  have h₁ := (convex_halfSpace_re_le (-(c*t))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => (Complex.norm_exp z).trans_le (Real.exp_le_exp.mpr hz)) (h A ha) (h B hb)
  rw [show -(B * t) - -(A * t) = -((B-A) * t) by ring, norm_neg, norm_mul,
    Complex.norm_of_nonneg ht.le] at h₁
  rw [norm_kernel, ofReal_re, kernel, kernel, ← mul_sub, norm_mul,
    Complex.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans_eq ?_
  rw [add_mul, one_mul, Real.exp_add]
  dsimp only [t]
  ring

private lemma kernel_bound (hJ : 0 < J) (p : ℝ) (hc : 0 < c) :
    ∃ M : ℝ, ∀ x : ℝ, ‖kernel J p c x‖ ≤ M := by
  let f := fun t : ℝ => t ^ J * rexp (-c * t)
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero J c hc
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds zero_lt_one))
  have hf : Continuous f := by
    unfold f
    exact (continuous_id'.rpow_const (fun _ => Or.inr hJ.le)).mul (by fun_prop)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (K := Icc (0 : ℝ) R) hf.continuousOn
  refine ⟨max B 1, fun x => ?_⟩
  rw [norm_kernel, Complex.ofReal_re, mul_comm J, Real.exp_mul, ← neg_mul]
  rcases le_total (rexp (p*x)) R with h'|h'
  · exact le_max_of_le_left (hB (mem_image_of_mem f ⟨(Real.exp_pos _).le,h'⟩))
  · exact le_max_of_le_right (hR _ h').le

private lemma envelope_bound (hJ : 0 < J) (p : ℝ) (hc : 0 < c) :
    ∃ M : ℝ, ∀ x : ℝ, envelope J p c x ≤ M := by
  obtain ⟨A,hA⟩ := kernel_bound hJ p hc
  obtain ⟨B,hB⟩ := kernel_bound (add_pos hJ one_pos) p hc
  exact ⟨A+B, fun x => add_le_add (hA x) (hB x)⟩

def changeKernel (J p : ℝ) (A B e w : ℂ) (x : ℝ) : ℂ :=
  w * ((1 + e) * kernel J p B x - kernel J p A x)

private lemma change_bound {A B : ℂ} (ha : c ≤ A.re) (hb : c ≤ B.re)
    (J p : ℝ) (e w : ℂ) (x : ℝ) :
    ‖changeKernel J p A B e w x‖ ≤ ‖w‖ * (‖e‖ + ‖B - A‖) * envelope J p c x := by
  have hn : ‖kernel J p B x‖ ≤ ‖kernel J p c x‖ := by
    rw [norm_kernel, norm_kernel, Complex.ofReal_re]
    gcongr
  rw [changeKernel, norm_mul, mul_assoc ‖w‖,
    show (1+e) * kernel J p B x - kernel J p A x =
      e * kernel J p B x + (kernel J p B x - kernel J p A x) by ring]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, add_mul, envelope]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hn.trans (le_add_of_nonneg_right (norm_nonneg _))) (norm_nonneg _))
    ((variation ha hb J p x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)))

private lemma change_integrable (hJ : 0 < J) (hp : 0 < p) {A B : ℂ}
    (ha : 0 < A.re) (hb : 0 < B.re) (e w : ℂ) :
    Integrable (changeKernel J p A B e w) :=
  (((kernel_integrable hJ hp hb).const_mul (1 + e)).sub
    (kernel_integrable hJ hp ha)).const_mul w

/-! ## Fourier transforms and translations -/

def twist (ξ x : ℝ) : ℂ := cexp (↑(-2 * π * x * ξ) * I)

@[simp] lemma twist_norm (ξ x : ℝ) : ‖twist ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma fourier_formula (f : ℝ → ℂ) (ξ : ℝ) : 𝓕 f ξ = ∫ x, twist ξ x * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  rfl

private lemma twist_integrable {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Integrable fun x => twist ξ x * f x := by
  have ht : Continuous (twist ξ) := by unfold twist; fun_prop
  refine hf.norm.mono' (ht.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by simp

private lemma fourier_mul_const (f : ℝ → ℂ) (a : ℂ) (ξ : ℝ) :
    𝓕 (fun x => a * f x) ξ = a * 𝓕 f ξ := by
  rw [fourier_formula, fourier_formula]
  simp_rw [mul_left_comm (twist ξ _) a]
  exact integral_const_mul a _

private lemma fourier_subtract {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  rw [fourier_formula, fourier_formula, fourier_formula]
  simp_rw [mul_sub]
  exact integral_sub (twist_integrable hf ξ) (twist_integrable hg ξ)

private lemma fourier_translate (f : ℝ → ℂ) (g ξ : ℝ) :
    𝓕 (fun y => f (y-g)) ξ = twist ξ g * 𝓕 f ξ := by
  rw [fourier_formula, fourier_formula,
    ← integral_add_right_eq_self (fun x => twist ξ x * f (x-g)) g]
  have h (x : ℝ) : twist ξ (x+g) = twist ξ g * twist ξ x := by
    unfold twist
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h, add_sub_cancel_right, mul_assoc]
  exact integral_const_mul _ _

/-- Formula for a single displaced exponential on the principal sheet. -/
lemma fourier_change (hJ : 0 < J) (hp : 0 < p) {A : ℂ} (ha : 0 < A.re)
    {d : ℂ} (hb : 0 < (A * cexp (p * d)).re) (hd : ‖(p : ℂ) * d‖ ≤ 1)
    (e w : ℂ) (ξ : ℝ) :
    𝓕 (changeKernel J p A (A * cexp (p * d)) e w) ξ =
      prefactor J p ξ * (w * cexp (s J p ξ * (Complex.log A / p)) *
       ((1+e) * cexp (s J p ξ * d) - 1)) := by
  have ha' : A ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha; exact lt_irrefl _ ha
  have arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have he := abs_le.mp ((Complex.abs_im_le_norm _).trans hd)
  have hl : Complex.log (A * cexp (p * d)) = Complex.log A + p * d := by
    conv_lhs => rw [← Complex.exp_log ha', ← Complex.exp_add]
    apply Complex.log_exp
    · rw [Complex.add_im, Complex.log_im]; linarith [Real.pi_gt_three]
    · rw [Complex.add_im, Complex.log_im]; linarith [Real.pi_gt_three]
  have hlog : Complex.log (A * cexp (p * d)) / p = Complex.log A / p + d := by
    rw [hl, add_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  unfold changeKernel
  rw [fourier_mul_const, fourier_subtract ((kernel_integrable hJ hp hb).const_mul (1+e))
    (kernel_integrable hJ hp ha), fourier_mul_const,
    fourier_kernel hJ hp hb, fourier_kernel hJ hp ha, hlog, mul_add, Complex.exp_add]
  ring

/-! ## Summing families with absolutely integrable differences -/

variable {ι : Type*}

structure Family (ι : Type*) where
  A : ι → ℂ
  B : ι → ℂ
  weight : ι → ℂ
  error : ι → ℂ
  shift : ι → ℝ

namespace Family
variable (F : Family ι)

def cost (i : ι) := ‖F.weight i‖ * (‖F.error i‖ + ‖F.B i - F.A i‖)
def atom (J p : ℝ) (i : ι) (y : ℝ) :=
  changeKernel J p (F.A i) (F.B i) (F.error i) (F.weight i) (y - F.shift i)
def difference (J p : ℝ) (y : ℝ) := ∑' i, F.atom J p i y

lemma cost_nonneg (i : ι) : 0 ≤ F.cost i := by
  unfold cost
  positivity

structure Bounds (c : ℝ) : Prop where
  pos : 0 < c
  left : ∀ i, c ≤ (F.A i).re
  right : ∀ i, c ≤ (F.B i).re
  sum : Summable F.cost

variable {F}

lemma Bounds.atom_bound (h : F.Bounds c) (J p : ℝ) (i : ι) (y : ℝ) :
    ‖F.atom J p i y‖ ≤ F.cost i * envelope J p c (y - F.shift i) :=
  change_bound (h.left i) (h.right i) J p (F.error i) (F.weight i) _

lemma Bounds.summable_atom (h : F.Bounds c) (hJ : 0 < J) (p y : ℝ) :
    Summable fun i => F.atom J p i y := by
  obtain ⟨M,hM⟩ := envelope_bound hJ p h.pos
  exact Summable.of_norm_bounded (h.sum.mul_right M) fun i =>
    (h.atom_bound J p i y).trans (mul_le_mul_of_nonneg_left (hM _) (F.cost_nonneg i))

lemma Bounds.continuous_difference (h : F.Bounds c) (hJ : 0 < J) (p : ℝ) :
    Continuous (F.difference J p) := by
  obtain ⟨M,hM⟩ := envelope_bound hJ p h.pos
  refine continuous_tsum (fun i => ?_) (h.sum.mul_right M) (fun i y =>
    (h.atom_bound J p i y).trans (mul_le_mul_of_nonneg_left (hM _) (F.cost_nonneg i)))
  unfold atom changeKernel kernel
  fun_prop

lemma Bounds.integrable_atom (h : F.Bounds c) (hJ : 0 < J) (hp : 0 < p) (i : ι) :
    Integrable (F.atom J p i) :=
  (change_integrable hJ hp (h.pos.trans_le (h.left i)) (h.pos.trans_le (h.right i))
    (F.error i) (F.weight i)).comp_sub_right (F.shift i)

lemma Bounds.summable_integral_norm (h : F.Bounds c) (hJ : 0 < J) (hp : 0 < p) :
    Summable fun i => ∫ y, ‖F.atom J p i y‖ := by
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
    ?_ (h.sum.mul_right (∫ x, envelope J p c x))
  intro i
  rw [← integral_sub_right_eq_self (envelope J p c) (F.shift i), ← integral_const_mul]
  exact integral_mono (h.integrable_atom hJ hp i).norm
    (((envelope_integrable hJ hp h.pos).comp_sub_right _).const_mul _) (h.atom_bound J p i)

variable [Countable ι]

theorem Bounds.integrable_difference (h : F.Bounds c) (hJ : 0 < J) (hp : 0 < p) :
    Integrable (F.difference J p) := by
  refine ⟨(h.continuous_difference hJ p).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral difference
  have hi := h.integrable_atom hJ hp
  have ha : ∀ i, AEMeasurable (fun x => ‖F.atom J p i x‖ₑ) volume :=
    fun i => (hi i).aestronglyMeasurable.enorm
  apply lt_of_le_of_lt (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm))
  rw [lintegral_tsum ha]
  have he (i : ι) := (ofReal_integral_norm_eq_lintegral_enorm (hi i)).symm
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (fun _ => norm_nonneg _))
    (h.summable_integral_norm hJ hp)]
  exact ENNReal.ofReal_lt_top

theorem Bounds.hasSum_fourier (h : F.Bounds c) (hJ : 0 < J) (hp : 0 < p) (ξ : ℝ) :
    HasSum (fun i => 𝓕 (F.atom J p i) ξ) (𝓕 (F.difference J p) ξ) := by
  have hs : Summable fun i => ∫ y, ‖twist ξ y * F.atom J p i y‖ := by
    simpa only [norm_mul, twist_norm, one_mul] using h.summable_integral_norm hJ hp
  simp_rw [fourier_formula, difference, ← tsum_mul_left]
  exact hasSum_integral_of_summable_integral_norm (fun i =>
    twist_integrable (h.integrable_atom hJ hp i) ξ) hs

theorem Bounds.zero_of_fourier_zero (h : F.Bounds c) (hJ : 0 < J) (hp : 0 < p)
    (hz : ∀ ξ : ℝ, 𝓕 (F.difference J p) ξ = 0) (y : ℝ) :
    F.difference J p y = 0 := by
  have hzero : 𝓕 (F.difference J p) = 0 := funext hz
  have hI : Integrable (𝓕 (F.difference J p)) := by rw [hzero]; exact integrable_zero _ _ _
  rw [← (h.integrable_difference hJ hp).fourierInv_fourier_eq hI
    (h.continuous_difference hJ p).continuousAt, hzero, Real.fourierInv_eq]
  simp

end Family

/-! ## Inverse-square cell weights -/

abbrev Site := Sites 5
abbrev Index := ℤ × Site

def attenuation (g : ℤ) : ℝ := if 0 ≤ g then (5 : ℝ) ^ (-g) else 0

lemma attenuation_nonneg (g : ℤ) : 0 ≤ attenuation g := by
  unfold attenuation
  split <;> positivity

lemma attenuation_le_one (g : ℤ) : attenuation g ≤ 1 := by
  unfold attenuation
  split
  · exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  · exact zero_le_one

lemma attenuation_summable : Summable fun g : ℤ => attenuation g ^ 2 := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine (summable_geometric_of_lt_one
      (by norm_num : 0 ≤ ((5 : ℝ) ^ 2)⁻¹) (by norm_num)).congr ?_
    intro n
    rw [attenuation, if_pos (Int.natCast_nonneg _), zpow_neg, zpow_natCast,
      inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  · refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    have hn' : n ≠ 0 := by simpa using hn
    rw [attenuation, if_neg (by omega), zero_pow (by decide : 2 ≠ 0)]

private lemma site_ne (m : Site) : m.val ≠ 0 :=
  fun h => m.property (h.symm ▸ dvd_zero _)

private lemma site_one_le (m : Site) : 1 ≤ ‖(m.val : ℂ)‖ := by
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (site_ne m)

/-- The offset vanishes at negative scales. -/
def offset (z : ℂ) (g : ℤ) := (attenuation g : ℂ) * z

/-- The symmetric average of the two inverse squares, including the unshifted negative scales. -/
def cellWeight (z : ℂ) (g : ℤ) (m : Site) : ℂ :=
  (1 / (m.val + offset z g) ^ 2 + 1 / (m.val - offset z g) ^ 2) / 2

def relError (z : ℂ) (g : ℤ) (m : Site) : ℂ :=
  (m.val : ℂ) ^ 2 * cellWeight z g m - 1

lemma weight_negative (z : ℂ) {g : ℤ} (hg : g < 0) (m : Site) :
    cellWeight z g m = siteWeight m := by
  simp only [cellWeight, offset, attenuation, if_neg (not_le.mpr hg), ofReal_zero, zero_mul,
    add_zero, sub_zero, siteWeight]
  push_cast
  ring

lemma weight_error_identity (z : ℂ) (g : ℤ) (m : Site) :
    siteWeight m * (1 + relError z g m) = cellWeight z g m := by
  have hm : (m.val : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (site_ne m)
  rw [siteWeight, relError, add_sub_cancel]
  push_cast
  field_simp

private lemma error_algebra {m : ℂ} (hm : m ≠ 0) (a : ℂ) :
    m ^ 2 * ((1 / (m + a) ^ 2 + 1 / (m - a) ^ 2) / 2) - 1 =
      (1 / (1 + a / m) ^ 2 + 1 / (1 - a / m) ^ 2) / 2 - 1 := by
  have hp : 1 + a/m = (m+a)/m := by field_simp
  have hn : 1 - a/m = (m-a)/m := by field_simp
  rw [hp, hn, div_pow, div_pow, one_div_div, one_div_div]
  ring

private lemma symmetric_error {r : ℂ} (hr : ‖r‖ ≤ 1/4) :
    ‖(1 / (1+r)^2 + 1 / (1-r)^2) / 2 - 1‖ ≤ 16 * ‖r‖ ^ 2 := by
  have hr2 : ‖r‖ ^ 2 ≤ 1/16 := by nlinarith [norm_nonneg r]
  have hden : 1/2 ≤ ‖1 - r^2‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (r^2)
    rw [norm_one, norm_pow] at h
    linarith
  have hne : 1 - r ^ 2 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hprod : (1+r)*(1-r) ≠ 0 := by rw [show (1+r)*(1-r) = 1-r^2 by ring]; exact hne
  obtain ⟨hp, hn⟩ := mul_ne_zero_iff.mp hprod
  have hform : (1 / (1+r)^2 + 1 / (1-r)^2) / 2 - 1 = r^2 * (3-r^2) / (1-r^2)^2 := by
    field_simp
    ring
  have hnum : ‖(3:ℂ) - r^2‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    norm_num
    linarith
  rw [hform, norm_div, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ (‖r‖ ^ 2 * 4) / ((1/2 : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

variable {z : ℂ}

/-- A quadratic bound with the scale cutoff and the extra inverse-square site factor. -/
theorem relError_bound (hz : ‖z‖ ≤ 1/4) (g : ℤ) (m : Site) :
    ‖relError z g m‖ ≤ 16 * (attenuation g * ‖z‖ / ‖(m.val : ℂ)‖) ^ 2 := by
  have hr : ‖offset z g / (m.val : ℂ)‖ =
      attenuation g * ‖z‖ / ‖(m.val : ℂ)‖ := by
    rw [norm_div, offset, norm_mul, Complex.norm_of_nonneg (attenuation_nonneg _)]
  have ht : ‖offset z g / (m.val : ℂ)‖ ≤ 1/4 := by
    rw [hr]
    exact (div_le_self (mul_nonneg (attenuation_nonneg _) (norm_nonneg _)) (site_one_le m)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (attenuation_le_one _)).trans hz)
  rw [relError, cellWeight, error_algebra (Int.cast_ne_zero.mpr (site_ne m)), ← hr]
  exact symmetric_error ht

lemma relError_uniform (hz : ‖z‖ ≤ 1/4) (g : ℤ) (m : Site) :
    ‖relError z g m‖ ≤ 16 * ‖z‖ ^ 2 * attenuation g ^ 2 := by
  refine (relError_bound hz g m).trans ?_
  rw [mul_assoc, ← mul_pow, mul_comm ‖z‖]
  have h := div_le_self (mul_nonneg (attenuation_nonneg g) (norm_nonneg z)) (site_one_le m)
  gcongr
  exact div_nonneg (mul_nonneg (attenuation_nonneg g) (norm_nonneg _)) (norm_nonneg _)

/-! ## Rates from 5-adic units and summable displacements -/

abbrev Samples := ℤ → Site → ℂ

/-- Half the uniform lower bound for the normalized rates. -/
def floorRate (J : ℝ) := (1 - Real.cos (2 * π / 5)) / uniformValue 5 J / 2

lemma floorRate_pos (hJ : 0 < J) : 0 < floorRate J :=
  div_pos (div_pos base_five_bound (uniformValue_pos (by decide) hJ)) two_pos

/-- Explicit, uniform smallness and the summability in the scale required in Section 9.1. -/
structure Control (J : ℝ) (d : Samples) : Prop where
  summable : ∃ v : ℤ → ℝ, Summable v ∧ ∀ g m, ‖d g m‖ ≤ v g
  small : ∀ g m, step 5 J * ‖d g m‖ ≤ min 1 (floorRate J / 4)

variable (η : Measure Units₅) [IsProbabilityMeasure η]

def baseRate (J : ℝ) (m : Site) := padicZ η J m / uniformValue 5 J

def adjustedRate (J : ℝ) (d : Samples) (g : ℤ) (m : Site) :=
  padicZ η J m * cexp (step 5 J * d g m)

def newRate (J : ℝ) (d : Samples) (g : ℤ) (m : Site) :=
  baseRate η J m * cexp (step 5 J * d g m)

lemma baseRate_norm (hJ : 0 < J) (m : Site) : ‖baseRate η J m‖ ≤ 2 := by
  have hρ : 0 < rho 5 J := Real.exp_pos _
  have hlt : rho 5 J < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (step_pos (by decide) hJ))
  have hC := uniformValue_pos (b := 5) (by decide) hJ
  have hs := summable_geometric_of_lt_one hρ.le hlt
  rw [baseRate, norm_div, Complex.norm_of_nonneg hC.le, div_le_iff₀ hC]
  refine (norm_tsum_le_tsum_norm (summable_padicZ η hJ m)).trans ?_
  refine ((summable_padicZ η hJ m).tsum_le_tsum ?_ (hs.mul_right 2)).trans ?_
  · intro n
    rw [norm_mul, Complex.norm_of_nonneg (pow_nonneg hρ.le _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ.le _)
    have h : ∀ᵐ u ∂η, ‖1 - chi (n+1) ((m.val : ℤ_[5]) * u.val)‖ ≤ 2 := by
      filter_upwards with u
      apply (norm_sub_le _ _).trans
      rw [norm_one, chi, Complex.norm_exp_ofReal_mul_I]
      norm_num
    simpa using norm_integral_le_of_norm_le_const h
  · rw [tsum_mul_right, tsum_geometric_of_lt_one hρ.le hlt, uniformValue]
    norm_num
    linarith

lemma baseRate_lower (hJ : 0 < J) (m : Site) :
    2 * floorRate J ≤ (baseRate η J m).re := by
  rw [baseRate, Complex.div_ofReal_re, floorRate, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (padicZ_lower_bound η hJ m)
    (uniformValue_pos (by decide) hJ).le

variable {d : Samples}

lemma Control.mul_le_one (hd : Control J d) (hJ : 0 < J) (g : ℤ) (m : Site) :
    ‖(step 5 J : ℂ) * d g m‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_of_nonneg (step_pos (by decide) hJ).le]
  exact (le_min_iff.mp (hd.small g m)).1

lemma newRate_dist (hJ : 0 < J) (hd : Control J d) (g : ℤ) (m : Site) :
    ‖newRate η J d g m - baseRate η J m‖ ≤ 4 * (step 5 J * ‖d g m‖) := by
  rw [newRate, ← mul_sub_one, norm_mul]
  refine (mul_le_mul (baseRate_norm η hJ m) (Complex.norm_exp_sub_one_le (hd.mul_le_one hJ g m))
    (norm_nonneg _) two_pos.le).trans_eq ?_
  rw [norm_mul, Complex.norm_of_nonneg (step_pos (by decide) hJ).le]
  ring

lemma newRate_lower (hJ : 0 < J) (hd : Control J d) (g : ℤ) (m : Site) :
    floorRate J ≤ (newRate η J d g m).re := by
  have h := (Complex.abs_re_le_norm (newRate η J d g m - baseRate η J m)).trans
    (newRate_dist η hJ hd g m)
  rw [Complex.sub_re, abs_le] at h
  linarith [baseRate_lower η hJ m, (le_min_iff.mp (hd.small g m)).2]

/-- The terms of the series, translated by their integer scales. -/
def data (J : ℝ) (z : ℂ) (d : Samples) : Family Index where
  A i := baseRate η J i.2
  B i := newRate η J d i.1 i.2
  weight i := siteWeight i.2
  error i := relError z i.1 i.2
  shift i := i.1

theorem data_bounds (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d) :
    (data η J z d).Bounds (floorRate J) := by
  have hc := floorRate_pos hJ
  have hp := step_pos (b := 5) (by decide) hJ
  refine ⟨hc, (fun i => (by linarith : floorRate J ≤ 2 * floorRate J).trans
    (baseRate_lower η hJ i.2)), fun i => newRate_lower η hJ hd i.1 i.2, ?_⟩
  obtain ⟨v,hv,hdv⟩ := hd.summable
  have hvp (g : ℤ) : 0 ≤ v g := (norm_nonneg _).trans (hdv g ⟨1,by decide⟩)
  let u := fun g => 16 * ‖z‖ ^ 2 * attenuation g ^ 2 + 4 * (step 5 J * v g)
  have hu : Summable u :=
    (attenuation_summable.mul_left (16 * ‖z‖ ^ 2)).add ((hv.mul_left (step 5 J)).mul_left 4)
  have hup : 0 ≤ u := by
    intro g
    have := hvp g
    change 0 ≤ 16 * ‖z‖ ^ 2 * attenuation g ^ 2 + 4 * (step 5 J * v g)
    positivity
  have hs := hu.mul_of_nonneg (summable_siteWeight 5) hup (fun i => norm_nonneg _)
  refine Summable.of_nonneg_of_le (Family.cost_nonneg _) ?_ hs
  rintro ⟨g,m⟩
  simp only [Family.cost, data, u]
  rw [mul_comm ‖siteWeight m‖]
  exact mul_le_mul_of_nonneg_right (add_le_add (relError_uniform hz g m)
    ((newRate_dist η hJ hd g m).trans (by gcongr; exact hdv _ _))) (norm_nonneg _)

/-! ## The full continuous-frequency equation -/

def siteSymbol (J : ℝ) (z : ℂ) (d : Samples) (ξ : ℝ) (g : ℤ) (m : Site) : ℂ :=
  siteWeight m * cexp (s J (step 5 J) ξ * displacement (padicZ η J) J m) *
    ((1 + relError z g m) * cexp (s J (step 5 J) ξ * d g m) - 1)

def frequencyTerm (J : ℝ) (z : ℂ) (d : Samples) (ξ : ℝ) (i : Index) : ℂ :=
  twist ξ i.1 * siteSymbol η J z d ξ i.1 i.2

def frequencySum (J : ℝ) (z : ℂ) (d : Samples) (ξ : ℝ) : ℂ :=
  ∑' g : ℤ, twist ξ g * ∑' m, siteSymbol η J z d ξ g m

/-- The normalized equation of Section 9.1. The envelope enters only by its nonvanishing. -/
def Q (J U : ℝ) (B : ℝ → ℝ) (z : ℂ) (d : Samples) (ξ : ℝ) : ℂ :=
  twist ξ U / (s J (step 5 J) ξ * B ξ) * frequencySum η J z d ξ

private lemma prefactor_ne (hJ : 0 < J) (hp : 0 < p) (ξ : ℝ) :
    prefactor J p ξ ≠ 0 :=
  div_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simpa using hJ))
    (Complex.ofReal_ne_zero.mpr hp.ne')

private lemma s_ne (hJ : 0 < J) (hp : 0 < p) (ξ : ℝ) : s J p ξ ≠ 0 := by
  have hs : (s J p ξ).re = -(J * p) := by simp [s]
  intro h
  rw [h, Complex.zero_re] at hs
  exact (neg_lt_zero.mpr (mul_pos hJ hp)).ne hs.symm

private lemma fourier_atom (hJ : 0 < J) (hd : Control J d) (z : ℂ) (ξ : ℝ) (i : Index) :
    𝓕 ((data η J z d).atom J (step 5 J) i) ξ =
      prefactor J (step 5 J) ξ * frequencyTerm η J z d ξ i := by
  have ha : 0 < (baseRate η J i.2).re :=
    (mul_pos two_pos (floorRate_pos hJ)).trans_le (baseRate_lower η hJ _)
  have hb := (floorRate_pos hJ).trans_le (newRate_lower η hJ hd i.1 i.2)
  have hl : Complex.log (baseRate η J i.2) / step 5 J = displacement (padicZ η J) J i.2 := by
    rw [displacement, baseRate, div_eq_inv_mul]
  unfold Family.atom
  simp only [data]
  rw [fourier_translate, newRate, fourier_change hJ (step_pos (by decide) hJ) ha hb
    (hd.mul_le_one hJ i.1 i.2), hl, frequencyTerm, siteSymbol]
  ring

theorem hasSum_frequency (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d) (ξ : ℝ) :
    HasSum (frequencyTerm η J z d ξ)
      ((prefactor J (step 5 J) ξ)⁻¹ *
        𝓕 ((data η J z d).difference J (step 5 J)) ξ) := by
  have hp := step_pos (b := 5) (by decide) hJ
  have hf := ((data_bounds η hJ hz hd).hasSum_fourier hJ hp ξ).mul_left
    (prefactor J (step 5 J) ξ)⁻¹
  simpa only [fourier_atom η hJ hd, inv_mul_cancel_left₀ (prefactor_ne hJ hp ξ)] using hf

theorem summable_frequency (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d) (ξ : ℝ) :
    Summable fun i => ‖frequencyTerm η J z d ξ i‖ := by
  letI : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal
  exact (hasSum_frequency η hJ hz hd ξ).summable.norm

theorem fourier_difference (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d) (ξ : ℝ) :
    𝓕 ((data η J z d).difference J (step 5 J)) ξ =
      prefactor J (step 5 J) ξ * frequencySum η J z d ξ := by
  have hs := hasSum_frequency η hJ hz hd ξ
  have he := hs.tsum_eq
  rw [hs.summable.tsum_prod] at he
  simp only [frequencyTerm, tsum_mul_left] at he
  rw [frequencySum, he, mul_inv_cancel_left₀ (prefactor_ne hJ (step_pos (by decide) hJ) ξ)]

variable {B : ℝ → ℝ} {U : ℝ}

/-- Exact transform of the difference, before the condition Q = 0 is used. -/
theorem fourier_difference_Q (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d)
    (hB : ∀ ξ, B ξ ≠ 0) (U ξ : ℝ) :
    𝓕 ((data η J z d).difference J (step 5 J)) ξ =
      prefactor J (step 5 J) ξ * s J (step 5 J) ξ * B ξ *
        cexp (↑(2 * π * U * ξ) * I) * Q η J U B z d ξ := by
  have hne := s_ne hJ (step_pos (b := 5) (by decide) hJ) ξ
  have hB' := Complex.ofReal_ne_zero.mpr (hB ξ)
  have ht : twist ξ U = (cexp (↑(2 * π * U * ξ) * I))⁻¹ := by
    rw [twist, neg_mul, neg_mul, neg_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  rw [fourier_difference η hJ hz hd, Q, ht]
  field_simp

theorem zero_difference (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d)
    (hB : ∀ ξ, B ξ ≠ 0) (hQ : ∀ ξ, Q η J U B z d ξ = 0) (y : ℝ) :
    (data η J z d).difference J (step 5 J) y = 0 := by
  refine (data_bounds η hJ hz hd).zero_of_fourier_zero hJ (step_pos (by decide) hJ) ?_ y
  intro ξ
  rw [fourier_difference_Q η hJ hz hd hB U ξ, hQ ξ, mul_zero]

/-! ## Recovery of the weighted series at each positive time -/

def time (J y : ℝ) : ℝ := rexp (step 5 J * y) / uniformValue 5 J
def factor (J y : ℝ) : ℂ := ↑(rexp (J * (step 5 J * y)))
def scale (g : ℤ) : ℂ := ↑((5 : ℝ) ^ ((-2 : ℤ) * g))

def weightedTerm (J : ℝ) (z : ℂ) (d : Samples) (t : ℝ) (i : Index) : ℂ :=
  scale i.1 * (cellWeight z i.1 i.2 *
    cexp (-(t * (↑(rho 5 J ^ i.1) : ℂ) * adjustedRate η J d i.1 i.2)))

/-- The nested sum in the power law with displaced rates and cell weights. -/
def weightedProfile (J : ℝ) (z : ℂ) (d : Samples) (t : ℝ) : ℂ :=
  ∑' g : ℤ, scale g * ∑' m : Site, cellWeight z g m *
    cexp (-(t * (↑(rho 5 J ^ g) : ℂ) * adjustedRate η J d g m))

lemma time_pos (hJ : 0 < J) (y : ℝ) : 0 < time J y :=
  div_pos (Real.exp_pos _) (uniformValue_pos (by decide) hJ)

lemma exists_time (hJ : 0 < J) {t : ℝ} (ht : 0 < t) : ∃ y, time J y = t := by
  have hp := step_pos (b := 5) (by decide) hJ
  have hC := uniformValue_pos (b := 5) (by decide) hJ
  refine ⟨Real.log (t * uniformValue 5 J) / step 5 J, ?_⟩
  rw [time, mul_div_cancel₀ _ hp.ne', Real.exp_log (mul_pos ht hC), mul_div_cancel_right₀ _ hC.ne']

lemma factor_ne (J y : ℝ) : factor J y ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

private lemma mass_shift (hJ : 0 < J) (y : ℝ) (g : ℤ) :
    (↑(rexp (J * (step 5 J * (y - g)))) : ℂ) = factor J y * scale g := by
  rw [factor, scale, ← Complex.ofReal_mul, ← Real.rpow_intCast,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5), ← Real.exp_add]
  congr 2
  unfold step
  push_cast
  field_simp
  ring

private lemma kernel_shift (hJ : 0 < J) (Z : ℂ) (y : ℝ) (g : ℤ) :
    kernel J (step 5 J) (Z / uniformValue 5 J) (y - g) =
      factor J y * scale g * cexp (-(time J y * (↑(rho 5 J ^ g) : ℂ) * Z)) := by
  have hr : rexp (step 5 J * (y - g)) = rexp (step 5 J * y) * rho 5 J ^ g := by
    rw [mul_sub, sub_eq_add_neg, Real.exp_add, ← neg_mul, Real.exp_mul (-step 5 J),
      Real.rpow_intCast, rho]
  rw [kernel, mass_shift hJ, hr, time, Complex.ofReal_mul, Complex.ofReal_div]
  congr 3
  ring

omit [IsProbabilityMeasure η] in
private lemma old_term (J t : ℝ) (g : ℤ) (m : Site) :
    Dterm (padicZ η J) J t (g,m) =
      scale g * (siteWeight m * cexp (-(t * (↑(rho 5 J ^ g) : ℂ) * padicZ η J m))) := by
  have h5 : (5 : ℝ) ^ ((-2 : ℤ) * g) = ((5 : ℝ) ^ g)⁻¹ ^ 2 := by
    rw [mul_comm, zpow_mul, zpow_neg, zpow_ofNat, inv_pow]
  rw [Dterm, scale, h5, siteWeight]
  push_cast
  ring_nf

omit [IsProbabilityMeasure η] in
theorem atom_identity (hJ : 0 < J) (z : ℂ) (d : Samples) (i : Index) (y : ℝ) :
    (data η J z d).atom J (step 5 J) i y =
      factor J y * (weightedTerm η J z d (time J y) i - Dterm (padicZ η J) J (time J y) i) := by
  rcases i with ⟨g,m⟩
  have hr : newRate η J d g m = adjustedRate η J d g m / uniformValue 5 J := by
    rw [newRate, adjustedRate, baseRate]
    ring
  simp only [Family.atom, data, changeKernel, weightedTerm]
  rw [hr, baseRate, kernel_shift hJ, kernel_shift hJ, old_term, mul_sub,
    ← mul_assoc (siteWeight m) (1 + relError z g m), weight_error_identity]
  ring

theorem weighted_summable (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d)
    {t : ℝ} (ht : 0 < t) : Summable fun i => ‖weightedTerm η J z d t i‖ := by
  letI : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal
  obtain ⟨y, rfl⟩ := exists_time hJ ht
  have h₁ := (data_bounds η hJ hz hd).summable_atom hJ (step 5 J) y
  have h₂ := (summable_padicD η hJ (time_pos hJ y)).of_norm
  apply Summable.norm
  refine (((h₁.mul_left (factor J y)⁻¹).add h₂).congr ?_)
  intro i
  rw [atom_identity η hJ, inv_mul_cancel_left₀ (factor_ne J y), sub_add_cancel]

lemma weighted_reindex (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d)
    {t : ℝ} (ht : 0 < t) :
    (∑' i, weightedTerm η J z d t i) = weightedProfile η J z d t := by
  rw [(weighted_summable η hJ hz hd ht).of_norm.tsum_prod]
  simp only [weightedProfile, weightedTerm, tsum_mul_left]

theorem difference_identity (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d) (y : ℝ) :
    (data η J z d).difference J (step 5 J) y =
      factor J y * (weightedProfile η J z d (time J y) - D (padicZ η J) J (time J y)) := by
  have ht := time_pos hJ y
  unfold Family.difference
  simp_rw [atom_identity η hJ, tsum_mul_left]
  rw [(weighted_summable η hJ hz hd ht).of_norm.tsum_sub (summable_padicD η hJ ht).of_norm,
    weighted_reindex η hJ hz hd ht, D]

/-- The continuous-frequency correction preserves the original return profile at every time. -/
theorem weighted_eq_original (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d)
    (hB : ∀ ξ, B ξ ≠ 0) (hQ : ∀ ξ, Q η J U B z d ξ = 0)
    {t : ℝ} (ht : 0 < t) :
    weightedProfile η J z d t = D (padicZ η J) J t := by
  obtain ⟨y, rfl⟩ := exists_time hJ ht
  have h := zero_difference η hJ hz hd hB hQ y
  rw [difference_identity η hJ hz hd] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (factor_ne J y))

/-- The discrete and continuous equations together give the weighted power law. -/
theorem weighted_power_law (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d)
    {lam : ℝ} (hzero : F (padicZ η J) J 0 = lam)
    (hF : ∀ k : ℤ, k ≠ 0 → F (padicZ η J) J k = 0)
    (hB : ∀ ξ, B ξ ≠ 0) (hQ : ∀ ξ, Q η J U B z d ξ = 0)
    {t : ℝ} (ht : 0 < t) :
    weightedProfile η J z d t = ↑(coefficient 5 J lam * t ^ (-J)) :=
  (weighted_eq_original η hJ hz hd hB hQ ht).trans (padicD_power_law η hJ hzero hF ht)

/-! ## Uniform estimates for the prescribed perturbations -/

/-- The displacement estimate in Section 9.2 implies the required smallness and summability. -/
theorem control_of_decay (hJ : 0 < J) {K : ℝ} (hK : 0 ≤ K)
    (hs : step 5 J * K ≤ min 1 (floorRate J / 4))
    (h : ∀ g m, ‖d g m‖ ≤ K / (1 + |(g : ℝ)|)^2) : Control J d := by
  have hp := step_pos (b := 5) (by decide) hJ
  constructor
  · refine ⟨fun g => K / (1 + |(g : ℝ)|)^2, ?_, h⟩
    have hs₀ : Summable fun g : ℤ => 1 / (g : ℝ)^2 :=
      Real.summable_one_div_int_pow.mpr (by decide)
    refine Summable.of_norm_bounded_eventually (hs₀.mul_left K) ?_
    filter_upwards [show ∀ᶠ g : ℤ in cofinite, g ≠ 0 from
      (finite_singleton (0 : ℤ)).compl_mem_cofinite] with g hg
    have hg' : (g : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hg
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, mul_one, ← sq_abs (g : ℝ)]
    gcongr
    linarith
  · intro g m
    refine le_trans (mul_le_mul_of_nonneg_left ((h g m).trans ?_) hp.le) hs
    exact div_le_self hK (one_le_pow₀ (by linarith [abs_nonneg (g : ℝ)]))

/-- Every perturbed rate has real part strictly greater than one quarter. -/
theorem adjustedRate_lower (hJ : 0 < J) (hd : Control J d) (g : ℤ) (m : Site) :
    1/4 < (adjustedRate η J d g m).re := by
  have h := newRate_lower η hJ hd g m
  have hC := uniformValue_pos (b := 5) (by decide) hJ
  have hr : newRate η J d g m = adjustedRate η J d g m / uniformValue 5 J := by
    rw [newRate, adjustedRate, baseRate]
    ring
  rw [hr, Complex.div_ofReal_re, floorRate, div_right_comm, div_le_div_iff_of_pos_right hC] at h
  have hc : Real.cos (2 * π / 5) < Real.cos (π / 3) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at hc
  linarith

private lemma inverse_prefactor_continuous (hJ : 0 < J) (hp : 0 < p) :
    Continuous fun ξ => (prefactor J p ξ)⁻¹ := by
  have hpar : Continuous (parameter J p) := by unfold parameter; fun_prop
  have hΓ : Continuous fun ξ => Complex.Gamma (parameter J p ξ) := by
    apply continuous_iff_continuousAt.mpr
    intro ξ
    have hn : ∀ n : ℕ, parameter J p ξ ≠ -(n : ℂ) := by
      intro n he
      have ha := congrArg Complex.re he
      rw [parameter_re, Complex.neg_re, Complex.natCast_re] at ha
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (Complex.continuousAt_Gamma _ hn).comp hpar.continuousAt
  exact (hΓ.div_const _).inv₀ (prefactor_ne hJ hp)

private lemma frequency_bound (hJ : 0 < J) (hd : Control J d) (z : ℂ) (ξ : ℝ) (i : Index) :
    ‖frequencyTerm η J z d ξ i‖ ≤ ‖(prefactor J (step 5 J) ξ)⁻¹‖ *
      ∫ y, ‖(data η J z d).atom J (step 5 J) i y‖ := by
  have hp := step_pos (b := 5) (by decide) hJ
  have hf := fourier_atom η hJ hd z ξ i
  rw [fourier_formula] at hf
  conv_lhs =>
    rw [← inv_mul_cancel_left₀ (prefactor_ne hJ hp ξ) (frequencyTerm η J z d ξ i), ← hf, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp

/-- The absolute frequency series converges uniformly on every compact frequency set. -/
theorem uniform_frequency_abs (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun S : Finset Index => fun ξ => ∑ i ∈ S, ‖frequencyTerm η J z d ξ i‖)
      (fun ξ => ∑' i, ‖frequencyTerm η J z d ξ i‖) atTop K := by
  have hp := step_pos (b := 5) (by decide) hJ
  have hs := (data_bounds η hJ hz hd).summable_integral_norm hJ hp
  obtain ⟨M,hM⟩ := hK.bddAbove_image (inverse_prefactor_continuous hJ hp).norm.continuousOn
  refine tendstoUniformlyOn_tsum (hs.mul_left M) ?_
  intro i ξ hξ
  rw [norm_norm]
  exact (frequency_bound η hJ hd z ξ i).trans (mul_le_mul_of_nonneg_right
    (hM (mem_image_of_mem _ hξ)) (integral_nonneg (fun _ => norm_nonneg _)))

/-- The original complex series has the same uniform convergence on compact frequency sets. -/
theorem uniform_frequency (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun S : Finset Index => fun ξ => ∑ i ∈ S, frequencyTerm η J z d ξ i)
      (frequencySum η J z d) atTop K := by
  have hp := step_pos (b := 5) (by decide) hJ
  have hs := (data_bounds η hJ hz hd).summable_integral_norm hJ hp
  obtain ⟨M,hM⟩ := hK.bddAbove_image (inverse_prefactor_continuous hJ hp).norm.continuousOn
  have hr : frequencySum η J z d = fun ξ => ∑' i, frequencyTerm η J z d ξ i := by
    funext ξ
    rw [((summable_frequency η hJ hz hd ξ).of_norm).tsum_prod]
    simp only [frequencySum, frequencyTerm, tsum_mul_left]
  rw [hr]
  refine tendstoUniformlyOn_tsum (hs.mul_left M) ?_
  intro i ξ hξ
  exact (frequency_bound η hJ hd z ξ i).trans (mul_le_mul_of_nonneg_right
    (hM (mem_image_of_mem _ hξ)) (integral_nonneg (fun _ => norm_nonneg _)))

/-! ## Consequence on a common neighborhood of the origin -/

/-- A uniform quadratic displacement estimate implies the profile for all sufficiently small
complex offsets simultaneously. The size of the neighborhood is independent of time. -/
theorem weighted_power_law_near_zero (hJ : 0 < J) {K : ℝ} (hK : 0 ≤ K)
    {D : ℂ → Samples}
    (hd : ∀ᶠ z : ℂ in 𝓝 0, ∀ g m, ‖D z g m‖ ≤ K * ‖z‖ ^ 2 / (1 + |(g : ℝ)|)^2)
    {lam : ℝ} (hzero : F (padicZ η J) J 0 = lam)
    (hF : ∀ k : ℤ, k ≠ 0 → F (padicZ η J) J k = 0)
    (hB : ∀ ξ, B ξ ≠ 0) (hQ : ∀ᶠ z : ℂ in 𝓝 0, ∀ ξ, Q η J U B z (D z) ξ = 0) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ t : ℝ, 0 < t →
      weightedProfile η J z (D z) t = ↑(coefficient 5 J lam * t ^ (-J)) := by
  have ht : Tendsto (fun z : ℂ => step 5 J * (K * ‖z‖ ^ 2)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => step 5 J * (K * ‖z‖ ^ 2)) := by fun_prop
    simpa using hc.tendsto (0 : ℂ)
  have hr : 0 < min 1 (floorRate J / 4) :=
    lt_min one_pos (div_pos (floorRate_pos hJ) (by norm_num))
  filter_upwards [hd, hQ, ht.eventually (gt_mem_nhds hr),
    Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/4)] with z hdz hQz hsz hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hdz' := control_of_decay hJ (mul_nonneg hK (sq_nonneg ‖z‖)) hsz.le hdz
  exact fun _ h => weighted_power_law η hJ hz.le hdz' hzero hF hB hQz h

/-- The normalized envelope for the two reflected branches of each level. -/
def bandEnvelope (W v : ℕ → ℝ) (ξ : ℝ) :=
  ∑' ℓ, W ℓ * (rexp (2 * π * v ℓ * ξ) + rexp (-(2 * π * v ℓ * ξ)))

/-- Summable nonnegative masses with a positive first mass and bounded heights suffice. -/
theorem bandEnvelope_pos {W v : ℕ → ℝ} (hs : Summable W)
    (hw : ∀ ℓ, 0 ≤ W ℓ) (hw0 : 0 < W 0) {M : ℝ} (hv : ∀ ℓ, |v ℓ| ≤ M)
    (ξ : ℝ) : 0 < bandEnvelope W v ξ := by
  let R := 2 * π * M * |ξ|
  have hb : ∀ ℓ, |2 * π * v ℓ * ξ| ≤ R := by
    intro ℓ
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv ℓ)
      (by positivity)) (abs_nonneg _)
  have hpos (ℓ : ℕ) : 0 ≤ W ℓ * (rexp (2 * π * v ℓ * ξ) + rexp (-(2 * π * v ℓ * ξ))) :=
    mul_nonneg (hw ℓ) (by positivity)
  have hsum : Summable fun ℓ =>
      W ℓ * (rexp (2 * π * v ℓ * ξ) + rexp (-(2 * π * v ℓ * ξ))) := by
    refine Summable.of_nonneg_of_le hpos ?_ (hs.mul_right (rexp R + rexp R))
    intro ℓ
    have h := abs_le.mp (hb ℓ)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (Real.exp_le_exp.mpr h.2) (Real.exp_le_exp.mpr (by linarith))) (hw ℓ)
  exact lt_of_lt_of_le (mul_pos hw0 (by positivity)) (hsum.le_tsum 0 (fun ℓ _ => hpos ℓ))

#print axioms fourier_change
#print axioms Family.Bounds.continuous_difference
#print axioms Family.Bounds.summable_integral_norm
#print axioms Family.Bounds.integrable_difference
#print axioms Family.Bounds.hasSum_fourier
#print axioms relError_bound
#print axioms data_bounds
#print axioms adjustedRate_lower
#print axioms uniform_frequency_abs
#print axioms uniform_frequency
#print axioms fourier_difference_Q
#print axioms difference_identity
#print axioms weighted_summable
#print axioms weighted_eq_original
#print axioms weighted_power_law
#print axioms weighted_power_law_near_zero
#print axioms bandEnvelope_pos

end ContinuousMellin
