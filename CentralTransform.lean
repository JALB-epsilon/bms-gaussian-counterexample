import CentralDecay
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Transform of the central profile

The factorization gives a whole-line transform and two half-line
transforms. On the negative half-line both the multiplier and the
frequency are reflected. The uncut Gaussian has its usual exact
Fourier transform.
-/

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate ContDiff
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open Construction ReturnBridge



lemma gauss_osc (y : ℝ) : Integrable (oscillate gauss y) := by
  refine (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).mono' ?_ ?_
  · unfold oscillate phase gauss
    fun_prop
  · exact Eventually.of_forall fun x => (norm_oscillate _ _ _).trans_le
      (abs_of_pos (gauss_pos x)).le

/-- The unnormalized transform of the standard Gaussian carries the factor
√(2π). -/
lemma whole_gauss (y : ℝ) : whole gauss y = ((√(2*π)*gauss y : ℝ):ℂ) := by
  have he : oscillate gauss y =
      fun x : ℝ => Complex.exp (Complex.I * (-(y:ℂ)) * x) *
        Complex.exp (-(1/2:ℂ)*(x:ℂ)^2) := by
    funext x
    rw [oscillate,gauss,phase,Complex.ofReal_exp]
    push_cast
    congr 2
    ring
  rw [whole,he,fourierIntegral_gaussian (b := 1/2) (by norm_num)]
  rw [gauss,Real.sqrt_eq_rpow,Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity : 0 ≤ 2*π), Complex.ofReal_exp]
  push_cast
  congr 2 <;> ring

lemma whole_gauss_add {T : ℝ} (y : ℝ) (h : Integrable (oscillate (cutoffError T) y)) :
    whole (terms 0 (stretch cutoff (width T))) y =
      ((√(2*π)*gauss y:ℝ):ℂ) + whole (cutoffError T) y := by
  have he : oscillate (terms 0 (stretch cutoff (width T))) y =
      fun x => oscillate gauss y x + oscillate (cutoffError T) y x := by
    funext x
    rw [oscillate,cutoffError_eq,Complex.ofReal_add,mul_add]
    rfl
  rw [← whole_gauss]
  unfold whole
  rw [he,integral_add (gauss_osc y) h]

/-- Separate a whole-line term and two cusp terms, reflecting the frequency on the
negative half-line. -/
lemma whole_split {f g u v : ℝ → ℝ} {a : ℝ} (y : ℝ)
    (hg : Integrable (oscillate g y)) (hu : Integrable (oscillate u y))
    (hv : Integrable (oscillate v (-y)))
    (hplus : ∀ x : ℝ, 0 ≤ x → f x = g x - a*u x)
    (hminus : ∀ x : ℝ, 0 ≤ x → f (-x) = g (-x) - a*v x) :
    whole f y = whole g y - (a:ℂ) * (half u y + half v (-y)) := by
  let U := (Ioi (0:ℝ)).indicator (oscillate u y)
  let V := (Iic (0:ℝ)).indicator (fun x => oscillate v (-y) (-x))
  have hi : Integrable U := hu.indicator measurableSet_Ioi
  have hj : Integrable V := hv.comp_neg.indicator measurableSet_Iic
  have he : oscillate f y = fun x => oscillate g y x - (a:ℂ) * (U x + V x) := by
    funext x
    rcases lt_or_ge 0 x with hx | hx
    · simp only [U,V,indicator_apply,mem_Ioi,mem_Iic,if_pos hx,if_neg (not_le.mpr hx),
        oscillate,hplus x hx.le,Complex.ofReal_sub,Complex.ofReal_mul]
      ring
    · have hh := hminus (-x) (neg_nonneg.mpr hx)
      rw [neg_neg] at hh
      have hp : phase (- -x) (-y) = phase (-x) y := by
        unfold phase
        push_cast
        congr 1
        ring
      simp only [U,V,indicator_apply,mem_Ioi,mem_Iic,if_pos hx,if_neg (not_lt.mpr hx),
        oscillate,hh,hp,Complex.ofReal_sub,Complex.ofReal_mul]
      ring
  have hU : (∫ x, U x) = half u y := integral_indicator measurableSet_Ioi
  have hV : (∫ x, V x) = half v (-y) := by
    have hh := integral_comp_neg_Ioi 0 (fun x => oscillate v (-y) (-x))
    simp only [neg_zero,neg_neg] at hh
    exact (integral_indicator measurableSet_Iic).trans hh.symm
  erw [whole,he,integral_sub hg ((hi.add hj).const_mul (a:ℂ))]
  erw [integral_const_mul,integral_add hi hj,hU,hV]
  rfl

def normalize := (1:ℝ)/(2*π)
lemma normalize_pos : 0 < normalize := by unfold normalize; positivity

lemma inverse_eq (f : ℝ → ℝ) (y : ℝ) :
    inverseRow (fun x => (f x:ℂ)) y = (normalize:ℂ) * whole f y := rfl

lemma inverse_norm (f : ℝ → ℝ) (y : ℝ) :
    ‖inverseRow (fun x => (f x:ℂ)) y‖ = normalize * ‖whole f y‖ := by
  rw [inverse_eq,norm_mul,Complex.norm_real, Real.norm_of_nonneg normalize_pos.le]

lemma inverse_re (f : ℝ → ℝ) (y : ℝ) :
    (inverseRow (fun x => (f x:ℂ)) y).re = normalize * (whole f y).re := by
  rw [inverse_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]


lemma rad_neg (y : ℝ) : rad (-y) = rad y := by simp [rad]
lemma gauss_neg (y : ℝ) : gauss (-y) = gauss y := by simp [gauss]

private lemma pair_bound {u v : ℝ → ℝ} {n : ℕ} {B : ℝ} (y : ℝ)
    (hu : ‖half u y‖ ≤ B/rad y^n)
    (hv : ‖half v (-y)‖ ≤ B/rad (-y)^n) :
    ‖half u y + half v (-y)‖ ≤ (2*B)/rad y^n := by
  rw [rad_neg] at hv
  exact (norm_add_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))

/-- This one estimate covers the unweighted profile and the multiplier case. -/
theorem inverse_upper {B n : ℕ} (k : ℕ) (hn : n < B)
    {A E t : ℝ} (hA : 0 < A) (hE : 0 < E) (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ C κ : ℝ, 0 < C → 0 < κ → ∀ P U V F : ℝ → ℝ,
      Regular B (C*A) P → Regular B (C*E) U → Regular B (C*E) V →
      (∀ x : ℝ, 0 ≤ x → F x = terms k P x - κ*t*terms n U x) →
      (∀ x : ℝ, 0 ≤ x → F (-x) = terms k P (-x) - κ*t*terms n V x) →
      ∀ y : ℝ, ‖inverseRow (fun x => (F x:ℂ)) y‖ ≤
        C * K * (1/rad y^B + κ/rad y^(n+1)) := by
  obtain ⟨D,hD,hbase⟩ := terms_controlled B k
  obtain ⟨H,hH,hpart⟩ := terms_controlled B n
  let M := normalize * (A*D*cost B)
  let L := normalize * (2*t*E*H*cost (n+1))
  have hnrm := normalize_pos
  have hM : 0 < M := by have := cost_pos B; unfold M; positivity
  have hL : 0 < L := by have := cost_pos (n+1); unfold L; positivity
  refine ⟨M+L, by positivity, ?_⟩
  intro C κ hC hκ P U V F hP hU hV hp hm y
  have hb := hbase _ _ hP
  have hu := hpart _ _ hU
  have hv := hpart _ _ hV
  have he := whole_split y (hb.osc y) (hu.osc y) (hv.osc (-y)) hp hm
  have hub := hu.half_decay hn (fun _ hi => terms_vanish hU.smooth (by omega) hi) y
  have hvb := hv.half_decay hn (fun _ hi => terms_vanish hV.smooth (by omega) hi) (-y)
  rw [inverse_norm,he]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hnrm.le).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_pos hκ ht).le]
  have hr := rad_pos y
  calc
    _ ≤ normalize * ((C*A*D * cost B)/rad y^B +
        κ*t * ((2*(C*E*H*cost (n+1)))/rad y^(n+1))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hb.whole_decay le_rfl y)
        (mul_le_mul_of_nonneg_left (pair_bound y hub hvb) (by positivity))) hnrm.le
    _ = C*M*(1/rad y^B) + C*L*(κ/rad y^(n+1)) := by unfold M L; ring
    _ ≤ _ := by
      rw [mul_add (C * (M+L))]
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL.le) hC.le) (by positivity))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hM.le) hC.le) (by positivity))

end AbsoluteMoment.Atomic.Central

