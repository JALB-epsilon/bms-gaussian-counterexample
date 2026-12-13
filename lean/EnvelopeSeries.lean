import SiteReadiness
import SevenSymbols
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The normalized frequency series

Multiplication by exp(−c ξ) leaves each branch proportion unchanged.
The common exponential can therefore be removed before differentiating.
The derivatives form locally uniformly summable series for every c.
The unshifted denominator is the envelope of Section 7.
-/

open Set Filter Real
open SectionSeven
open SectionNine (dyad Window Profile Symbol ScaledAt)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


def slope (c : ℝ) (ℓ : ℕ) (τ : Bool) :=
  2 * π * SectionNine.sign τ * S.v ℓ - c

def tilted (c : ℝ) (ℓ : ℕ) (τ : Bool) (ξ : ℝ) :=
  S.W ℓ * Real.exp (S.slope c ℓ τ * ξ)

def slice (c : ℝ) (i ℓ : ℕ) (ξ : ℝ) :=
  ∑ τ : Bool, S.slope c ℓ τ ^ i * S.tilted c ℓ τ ξ

def series (c : ℝ) (i : ℕ) (ξ : ℝ) := ∑' ℓ, S.slice c i ℓ ξ

lemma tilted_eq (c : ℝ) (ℓ : ℕ) (τ : Bool) (ξ : ℝ) :
    S.tilted c ℓ τ ξ = branch S.W S.v ℓ τ ξ * Real.exp (-c * ξ) := by
  rw [tilted,slope,branch,mul_assoc (S.W ℓ),← Real.exp_add,sub_mul,sub_eq_add_neg,neg_mul]

lemma tilted_pos (c : ℝ) (ℓ : ℕ) (τ : Bool) (ξ : ℝ) : 0 < S.tilted c ℓ τ ξ :=
  mul_pos (S.W_pos _) (Real.exp_pos _)

lemma tilted_zero (ℓ : ℕ) (τ : Bool) (ξ : ℝ) :
    S.tilted 0 ℓ τ ξ = branch S.W S.v ℓ τ ξ := by simp [tilted_eq]

lemma slope_zero_abs (ℓ : ℕ) (τ : Bool) :
    |S.slope 0 ℓ τ| = 2 * π * S.v ℓ := by
  have := S.v_pos ℓ
  cases τ <;> simp [slope,SectionNine.sign,abs_of_pos,mul_neg,
    show 0 < 2 * π * S.v ℓ by positivity]

lemma slope_bound (c : ℝ) (ℓ : ℕ) (τ : Bool) :
    |S.slope c ℓ τ| ≤ 2 * π * S.vInf + |c| := by
  rw [show S.slope c ℓ τ = S.slope 0 ℓ τ - c by simp [slope]]
  exact (abs_sub _ _).trans (add_le_add_left ((S.slope_zero_abs ℓ τ).trans_le
    (mul_le_mul_of_nonneg_left (S.v_le_limit ℓ) (by positivity))) _)

lemma slice_deriv (c : ℝ) (i ℓ : ℕ) (ξ : ℝ) :
    HasDerivAt (S.slice c i ℓ) (S.slice c (i+1) ℓ ξ) ξ := by
  unfold slice
  refine HasDerivAt.fun_sum (A := fun τ y => S.slope c ℓ τ ^ i * S.tilted c ℓ τ y)
    (fun τ _ => ?_)
  have h := (((hasDerivAt_id' ξ).const_mul (S.slope c ℓ τ)).exp.const_mul (S.W ℓ)).const_mul
    (S.slope c ℓ τ ^ i)
  unfold tilted
  convert h using 1
  ring

lemma slice_bound (c R : ℝ) (i ℓ : ℕ) {ξ : ℝ} (hξ : |ξ| ≤ R) :
    ‖S.slice c i ℓ ξ‖ ≤
    (2 * (2*π*S.vInf + |c|)^i * Real.exp ((2*π*S.vInf + |c|)*R)) * S.W ℓ := by
  have hv := S.vInf_pos
  have hw := S.W_pos ℓ
  have hb (τ : Bool) : ‖S.slope c ℓ τ ^ i * S.tilted c ℓ τ ξ‖ ≤
      (2*π*S.vInf + |c|)^i * (S.W ℓ * Real.exp ((2*π*S.vInf + |c|)*R)) := by
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (S.tilted_pos _ _ _ _)]
    apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (S.slope_bound c ℓ τ) i) _
      (S.tilted_pos _ _ _ _).le (by positivity)
    apply mul_le_mul_of_nonneg_left _ hw.le
    rw [Real.exp_le_exp]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul (S.slope_bound c ℓ τ) hξ (abs_nonneg _) (by positivity)))
  rw [slice,Fintype.sum_bool]
  exact (norm_add_le _ _).trans (by linarith [hb true,hb false])

lemma slice_summable (c : ℝ) (i : ℕ) (ξ : ℝ) :
    Summable (fun ℓ => S.slice c i ℓ ξ) :=
  Summable.of_norm_bounded (S.W_summable.mul_left _)
    (fun ℓ => S.slice_bound c |ξ| i ℓ le_rfl)

lemma series_deriv (c : ℝ) (i : ℕ) (ξ : ℝ) :
    HasDerivAt (S.series c i) (S.series c (i+1) ξ) ξ := by
  let R := |ξ| + 1
  have hm : ξ ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  refine hasDerivAt_tsum_of_isPreconnected (g := S.slice c i) (g' := S.slice c (i+1))
    (S.W_summable.mul_left (2*(2*π*S.vInf+|c|)^(i+1)*Real.exp ((2*π*S.vInf+|c|)*R)))
    isOpen_Ioo isPreconnected_Ioo (fun ℓ y _ => S.slice_deriv c i ℓ y)
    (fun ℓ _ hy => S.slice_bound c R (i+1) ℓ (abs_lt.mpr hy).le) hm
    (S.slice_summable c i ξ) hm

lemma series_iterated (c : ℝ) (i : ℕ) :
    iteratedDeriv i (S.series c 0) = S.series c i := by
  induction i with
  | zero => exact iteratedDeriv_zero
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun ξ => (S.series_deriv c i ξ).deriv

lemma series_smooth (c : ℝ) : ContDiff ℝ ∞ (S.series c 0) := by
  have hd (i : ℕ) : Differentiable ℝ (iteratedDeriv i (S.series c 0)) := by
    rw [S.series_iterated]
    exact fun ξ => (S.series_deriv c i ξ).differentiableAt
  exact contDiff_iff_iteratedDeriv.mpr ⟨fun i _ => (hd i).continuous,fun i _ => hd i⟩

lemma tilted_smooth (c : ℝ) (ℓ : ℕ) (τ : Bool) :
    ContDiff ℝ ∞ (S.tilted c ℓ τ) :=
  contDiff_const.mul (contDiff_const.mul contDiff_id).exp

lemma tilted_iterated (c : ℝ) (ℓ : ℕ) (τ : Bool) (i : ℕ) (ξ : ℝ) :
    iteratedDeriv i (S.tilted c ℓ τ) ξ = S.slope c ℓ τ ^ i * S.tilted c ℓ τ ξ := by
  unfold tilted
  erw [iteratedDeriv_const_mul (S.W ℓ)
      (show ContDiffAt ℝ i (fun x => Real.exp (S.slope c ℓ τ * x)) ξ from
        (contDiff_const.mul contDiff_id).exp.contDiffAt), iteratedDeriv_exp_const_mul]
  ring

lemma envelope_summable (ξ : ℝ) :
    Summable fun ℓ => ∑ τ : Bool, branch S.W S.v ℓ τ ξ := by
  simpa only [slice,pow_zero,one_mul,tilted_zero] using S.slice_summable 0 0 ξ

lemma series_zero (c ξ : ℝ) :
    S.series c 0 ξ = envelope S.W S.v ξ * Real.exp (-c*ξ) := by
  simp only [series,slice,pow_zero,one_mul,tilted_eq,←Finset.sum_mul,
    (S.envelope_summable ξ).tsum_mul_right,envelope]

lemma series_envelope : S.series 0 0 = envelope S.W S.v := by
  funext ξ
  simp [series_zero]

/-- Smoothness of the unshifted envelope, at every order. -/
theorem envelope_smooth : ContDiff ℝ ∞ (envelope S.W S.v) := by
  rw [← S.series_envelope]
  exact S.series_smooth _

end SectionFive.Scale
