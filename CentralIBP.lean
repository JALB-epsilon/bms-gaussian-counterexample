import CentralGaussian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Whole-line and half-line Fourier identities

The derivative of the negative-frequency phase is -iy times that phase.
The Gaussian envelope makes the boundary terms at infinity vanish.
The half-line transform retains the right-hand derivatives at zero.
-/

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate ContDiff
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open Construction ReturnBridge


def freq (y : ℝ) := (y:ℂ)*Complex.I
def oscillate (f : ℝ → ℝ) (y x : ℝ) := phase (-x) y * (f x:ℂ)
/-- Unnormalized Fourier transform with the sign convention of
inverseRow. -/
def whole (f : ℝ → ℝ) (y : ℝ) := ∫ x, oscillate f y x
/-- Positive half-line contribution to the unnormalized Fourier
transform. -/
def half (f : ℝ → ℝ) (y : ℝ) := ∫ x in Ioi (0:ℝ), oscillate f y x
def mass := ∫ x, envelope x

variable {N n : ℕ} {A : ℝ} {f : ℝ → ℝ}

lemma norm_freq (y : ℝ) : ‖freq y‖ = |y| := by
  rw [freq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

lemma norm_oscillate (f : ℝ → ℝ) (y x : ℝ) : ‖oscillate f y x‖ = |f x| := by
  have hp : ‖phase (-x) y‖ = 1 := by
    simpa only [phase,Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (-x*y)
  rw [oscillate,norm_mul,hp,one_mul,Complex.norm_real,Real.norm_eq_abs]

lemma mass_nonneg : 0 ≤ mass := integral_nonneg (fun _ => (Real.exp_pos _).le)

lemma envelope_integrable : Integrable envelope :=
  integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/8)

lemma Controlled.integrable (h : Controlled N A f) (hn : n ≤ N) (y : ℝ) :
    Integrable (oscillate (iteratedDeriv n f) y) := by
  have hc := h.smooth.continuous_iteratedDeriv n (cd_le hn)
  refine (envelope_integrable.const_mul A).mono' ?_ (Eventually.of_forall fun x => ?_)
  · unfold oscillate phase
    fun_prop
  · rw [norm_oscillate]
    exact h.estimate n hn x

lemma Controlled.osc (h : Controlled N A f) (y : ℝ) : Integrable (oscillate f y) := by
  simpa only [iteratedDeriv_zero] using h.integrable (Nat.zero_le N) y

private lemma Controlled.limit (h : Controlled N A f) (hn : n ≤ N) (y : ℝ)
    {L : Filter ℝ} (hs : Tendsto (fun x : ℝ => x^2) L atTop) :
    Tendsto (oscillate (iteratedDeriv n f) y) L (𝓝 0) := by
  have ht : Tendsto envelope L (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (by norm_num : -(1/8:ℝ) < 0))
  refine squeeze_zero_norm (a := fun x => A * envelope x) (fun x => ?_) ?_
  · rw [norm_oscillate]
    exact h.estimate n hn x
  · simpa only [mul_zero] using ht.const_mul A

lemma Controlled.osc_bound (h : Controlled N A f) (hn : n ≤ N) (y : ℝ) :
    (∫ x, ‖oscillate (iteratedDeriv n f) y x‖) ≤ A * mass := by
  rw [mass, ← integral_const_mul]
  refine integral_mono (h.integrable hn y).norm (envelope_integrable.const_mul A) ?_
  intro x
  dsimp only
  rw [norm_oscillate]
  exact h.estimate n hn x

lemma Controlled.whole_bound (h : Controlled N A f) (hn : n ≤ N) (y : ℝ) :
    ‖whole (iteratedDeriv n f) y‖ ≤ A * mass :=
  norm_integral_le_integral_norm _ |>.trans (h.osc_bound hn y)

lemma Controlled.half_bound (h : Controlled N A f) (hn : n ≤ N) (y : ℝ) :
    ‖half (iteratedDeriv n f) y‖ ≤ A * mass :=
  (norm_integral_le_integral_norm _).trans ((setIntegral_le_integral
    (h.integrable hn y).norm (Eventually.of_forall fun _ => norm_nonneg _)).trans (h.osc_bound hn y))

private lemma phase_derivative (y x : ℝ) :
    HasDerivAt (fun t => phase (-t) y) (-freq y * phase (-x) y) x := by
  have hd := ((((hasDerivAt_id' x).neg.ofReal_comp).mul_const (y:ℂ)).mul_const Complex.I).cexp
  convert hd using 1
  unfold freq phase
  simp only [Pi.neg_apply]
  push_cast
  ring

private lemma Controlled.osc_derivative (h : Controlled N A f) (hn : n < N) (y x : ℝ) :
    HasDerivAt (oscillate (iteratedDeriv n f) y)
      (oscillate (iteratedDeriv (n+1) f) y x - freq y * oscillate (iteratedDeriv n f) y x) x := by
  have hlt : (n:WithTop ℕ∞) < N := WithTop.coe_lt_coe.mpr (ENat.coe_lt_coe.mpr hn)
  have hd := (h.smooth.differentiable_iteratedDeriv n hlt x).hasDerivAt
  convert (phase_derivative y x).mul hd.ofReal_comp using 1
  rw [iteratedDeriv_succ,oscillate,oscillate]
  ring

lemma Controlled.whole_step (h : Controlled N A f) (hn : n < N) (y : ℝ) :
    freq y * whole (iteratedDeriv n f) y = whole (iteratedDeriv (n+1) f) y := by
  have ht : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hb : Tendsto (fun x : ℝ => x^2) atBot atTop := by
    simpa [Function.comp_def] using ht.comp tendsto_neg_atBot_atTop
  have hi := h.integrable (n := n+1) hn y
  have hj := (h.integrable hn.le y).const_mul (freq y)
  have he := integral_of_hasDerivAt_of_tendsto (h.osc_derivative hn y)
    (hi.sub hj) (h.limit hn.le y hb) (h.limit hn.le y ht)
  erw [integral_sub hi hj,integral_const_mul,sub_zero,sub_eq_zero] at he
  exact he.symm

lemma Controlled.half_step (h : Controlled N A f) (hn : n < N) (y : ℝ) :
    freq y * half (iteratedDeriv n f) y =
      ((iteratedDeriv n f (0:ℝ):ℝ):ℂ) + half (iteratedDeriv (n+1) f) y := by
  have ht : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hi := (h.integrable (n := n+1) hn y).integrableOn (s := Ioi (0:ℝ))
  have hj := ((h.integrable hn.le y).const_mul (freq y)).integrableOn (s := Ioi (0:ℝ))
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ => h.osc_derivative hn y x) (hi.sub hj) (h.limit hn.le y ht)
  have hz : oscillate (iteratedDeriv n f) y 0 = ((iteratedDeriv n f (0:ℝ):ℝ):ℂ) := by
    simp [oscillate,phase]
  erw [integral_sub hi hj,integral_const_mul,hz] at he
  have he' := sub_eq_sub_iff_add_eq_add.mp he
  rw [zero_add,add_comm] at he'
  exact he'.symm


lemma Controlled.whole_power (h : Controlled N A f) (hn : n ≤ N) (y : ℝ) :
    freq y ^ n * whole f y = whole (iteratedDeriv n f) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih (by omega), h.whole_step hn]

lemma Controlled.half_power (h : Controlled N A f) (hn : n ≤ N)
    (hz : ∀ i < n, iteratedDeriv i f 0 = 0) (y : ℝ) :
    freq y ^ n * half f y = half (iteratedDeriv n f) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih (by omega) (fun i hi => hz i (by omega)),
      h.half_step hn, hz n (by omega),Complex.ofReal_zero, zero_add]

/-- Isolate the first boundary term at zero after the lower derivatives
vanish. -/
lemma Controlled.half_leading (h : Controlled N A f) (hn : n < N)
    (hz : ∀ i < n, iteratedDeriv i f 0 = 0) (y : ℝ) :
    freq y ^ (n+1) * half f y =
      ((iteratedDeriv n f (0:ℝ):ℝ):ℂ) + half (iteratedDeriv (n+1) f) y := by
  rw [pow_succ',mul_assoc,h.half_power hn.le hz, h.half_step hn]

/-- One more integration by parts bounds the residual at large
frequencies. -/
lemma Controlled.half_remainder (h : Controlled N A f) (hn : n < N) (y : ℝ) :
    |y| * ‖half (iteratedDeriv n f) y‖ ≤ A * (1+mass) := by
  rw [← norm_freq,← norm_mul,h.half_step hn]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs,mul_add,mul_one]
  exact add_le_add (by simpa [envelope] using h.estimate n hn.le 0)
    (h.half_bound (n := n+1) hn y)

end AbsoluteMoment.Atomic.Central

