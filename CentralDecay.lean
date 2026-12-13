import CentralIBP
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Fourier bounds and the sign of the cusp

At order 4j+6 the phase power is a negative real. The positive
right derivative of order 4j+5 therefore contributes a negative
real part to the transform on each half-line. One more integration
by parts makes this sign uniform outside a fixed interval.
-/

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate ContDiff
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open Construction ReturnBridge


variable {N n k j : ℕ} {A L : ℝ} {f : ℝ → ℝ}

lemma rad_one (y : ℝ) : 1 ≤ rad y := le_add_of_nonneg_right (abs_nonneg _)
lemma rad_pos (y : ℝ) : 0 < rad y := zero_lt_one.trans_le (rad_one y)

def cost (n : ℕ) := (2:ℝ)^n * (1+mass)
lemma cost_pos (n : ℕ) : 0 < cost n := by
  have := mass_nonneg
  unfold cost
  positivity

private lemma weighted {y a : ℝ} (ha : 0 ≤ a) (hA : 0 < A) (hn : ℕ)
    (hl : a ≤ A * mass) (hh : |y|^hn * a ≤ A*(1+mass)) :
    a ≤ A * cost hn / rad y ^ hn := by
  have hr := rad_pos y
  rw [le_div_iff₀ (by positivity),mul_comm a,cost,
    show A * ((2:ℝ)^hn * (1+mass)) = 2^hn * (A*(1+mass)) by ring]
  rcases le_total |y| 1 with hy | hy
  · have hu : rad y ≤ 2 := by unfold rad; linarith
    exact mul_le_mul (pow_le_pow_left₀ hr.le hu _) (hl.trans (by nlinarith)) ha (by positivity)
  · have hu : rad y ≤ 2*|y| := by unfold rad; linarith
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hu hn) ha).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem Controlled.whole_decay (h : Controlled N A f) (hn : n ≤ N) (y : ℝ) :
    ‖whole f y‖ ≤ A * cost n / rad y ^ n := by
  apply weighted (norm_nonneg _) h.pos
  · simpa only [iteratedDeriv_zero] using h.whole_bound (Nat.zero_le N) y
  · rw [← norm_freq,← norm_pow,← norm_mul,h.whole_power hn]
    exact (h.whole_bound hn y).trans (by nlinarith [h.pos])

theorem Controlled.half_decay (h : Controlled N A f) (hn : n < N)
    (hz : ∀ i < n, iteratedDeriv i f 0 = 0) (y : ℝ) :
    ‖half f y‖ ≤ A * cost (n+1) / rad y ^ (n+1) := by
  apply weighted (norm_nonneg _) h.pos
  · simpa only [iteratedDeriv_zero] using h.half_bound (Nat.zero_le N) y
  · rw [pow_succ',mul_assoc, ← norm_freq,← norm_pow,← norm_mul (freq y ^ n),
      h.half_power hn.le hz,norm_freq]
    exact h.half_remainder hn y

/-- The congruence m = 4j+6 gives a negative real phase power. -/
lemma freq_sign (j : ℕ) (y : ℝ) : freq y ^ m j = -((|y|^(m j):ℝ):ℂ) := by
  have hI : Complex.I ^ m j = -1 := by
    rw [m, show 4*j+6 = 4*(j+1)+2 by omega,pow_add,pow_mul,
      Complex.I_pow_four,one_pow,one_mul,Complex.I_sq]
  have he : Even (m j) := ⟨2*j+3, by unfold m; omega⟩
  rw [freq,mul_pow,hI,he.pow_abs,Complex.ofReal_pow,mul_neg_one]

/-- Bound the distance from the scaled real part to the signed boundary
term. -/
lemma Controlled.leading (h : Controlled N A f) (hn : m j < N)
    (hz : ∀ i < alpha j, iteratedDeriv i f 0 = 0)
    (hd : iteratedDeriv (alpha j) f 0 = L) (y : ℝ) :
    |y| * |-|y|^(m j) * (half f y).re - L| ≤ A*(1+mass) := by
  have he := h.half_leading (n := alpha j) (show alpha j < N from
    lt_of_lt_of_le (show alpha j < m j by unfold alpha m; omega) hn.le) hz y
  rw [show alpha j + 1 = m j from rfl,freq_sign,hd] at he
  have he' : -|y|^(m j) * (half f y).re - L =
      (half (iteratedDeriv (m j) f) y).re := by
    have hh := congrArg Complex.re he
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.add_re, neg_zero, zero_mul, sub_zero] at hh
    linarith
  rw [he']
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans
    (h.half_remainder hn y)

lemma gaussian_real (y : ℝ) : gauss y = Real.exp (-y^2/2) := by
  unfold gauss
  congr 1
  ring

lemma gauss_pos (y : ℝ) : 0 < gauss y := Real.exp_pos _

/-- A uniform lower bound at infinity, with a Gaussian loss on a compact set. -/
theorem lower_half {A L : ℝ} (hA : 0 < A) (hL : 0 < L) (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (f : ℝ → ℝ), Controlled N A f → m j < N →
      (∀ i < alpha j, iteratedDeriv i f 0 = 0) →
      iteratedDeriv (alpha j) f 0 = L → ∀ y : ℝ,
      (half f y).re + (L/2) / rad y ^ m j ≤ B * gauss y := by
  let Y := 1 + 2*A*(1+mass)/L
  have hm := mass_nonneg
  have hY : 0 < Y := by unfold Y; positivity
  let B := (A*mass + L/2) / gauss Y
  have hB : 0 < B := div_pos (by positivity) (gauss_pos _)
  refine ⟨B,hB,?_⟩
  intro N f h hn hz hd y
  rcases le_or_gt |y| Y with hy | hy
  · have h1 : (half f y).re ≤ A * mass := by
      refine (Complex.re_le_norm _).trans ?_
      simpa only [iteratedDeriv_zero] using h.half_bound (Nat.zero_le N) y
    have h2 : L/2 / rad y ^ m j ≤ L/2 :=
      div_le_self (by positivity) (one_le_pow₀ (rad_one y))
    have hg : gauss Y ≤ gauss y := by
      apply Real.exp_le_exp.mpr
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hy 2, sq_abs y]
    have he : B * gauss Y = A*mass + L/2 := div_mul_cancel₀ _ (gauss_pos _).ne'
    exact (add_le_add h1 h2).trans (he.symm.trans_le
      (mul_le_mul_of_nonneg_left hg hB.le))
  · have hp := hY.trans hy
    have h1 := h.leading hn hz hd y
    have h2 : |-|y|^(m j) * (half f y).re - L| ≤ L/2 := by
      apply le_of_mul_le_mul_left _ hp
      refine h1.trans ?_
      have ht : 2*A*(1+mass)/L < |y| := by unfold Y at hy; linarith
      rw [div_lt_iff₀ hL] at ht
      linarith
    have h3 : L/2 / |y| ^ m j ≤ -(half f y).re := by
      rw [div_le_iff₀ (by positivity)]
      linarith [(abs_le.mp h2).1]
    have h4 : |y| ≤ rad y := le_add_of_nonneg_left zero_le_one
    have h5 : L/2 / rad y ^ m j ≤ -(half f y).re :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hp.le h4 _)).trans h3
    exact (show (half f y).re + L/2 / rad y ^ m j ≤ 0 by linarith).trans
      (mul_pos hB (gauss_pos _)).le

end AbsoluteMoment.Atomic.Central

