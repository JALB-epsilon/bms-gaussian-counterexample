import EnvelopeSlopes

/-!
# A finite derivative bound for a quotient

Starting from g f = numerator, isolate the term containing the highest
derivative of f. All remaining terms use lower derivatives. Their
binomial coefficients sum to at most 16 through order four. This
keeps the growth factor at the order of differentiation.
-/

open Set Filter Real
open SectionSeven
open SectionNine (dyad Window Profile Symbol ScaledAt)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


private lemma choose_budget {i : ℕ} (hi : i ≤ 4) :
    (∑ j ∈ Finset.range i, (i.choose j:ℝ)) ≤ 16 := by
  have h : (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)) = (2:ℝ)^i := by
    exact_mod_cast Nat.sum_range_choose i
  rw [Finset.sum_range_succ,Nat.choose_self,Nat.cast_one] at h
  have ht : (2:ℝ)^i ≤ 2^4 := pow_le_pow_right₀ (by norm_num) hi
  linarith

private lemma scaled_product_tail {K H R A Q x : ℝ} {f g : ℝ → ℝ} {i : ℕ}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hR : 0 ≤ R) (hA : 0 ≤ A) (hQ : 1 ≤ Q)
    (hg : 0 < g x) (hi : i ≤ 4)
    (hden : ∀ j : ℕ, j ≤ 4 → K^j * |iteratedDeriv j g x| ≤ H * R^j * g x)
    (hprev : ∀ j, j < i → K^j * |iteratedDeriv j f x| ≤ Q^(j+1) * R^j * A) :
    K^i * |∑ j ∈ Finset.range i, (i.choose j:ℝ) * iteratedDeriv j f x *
      iteratedDeriv (i-j) g x| ≤ 16 * (Q^i * H * R^i * A * g x) := by
  have hq : 0 < Q := by linarith
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (pow_nonneg hK i)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range i, (i.choose j:ℝ) * (Q^i * H * R^i * A * g x) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hsub := (Nat.sub_le i j).trans hi
      have hf := (hprev j hj').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ (Nat.succ_le_of_lt hj'))
          (pow_nonneg hR j)) hA)
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have hb := mul_le_mul_of_nonneg_left
        (mul_le_mul hf (hden _ hsub) (by positivity) (by positivity))
          (Nat.cast_nonneg (α := ℝ) (i.choose j))
      have hKe : K^i = K^j * K^(i-j) := by rw [← pow_add,Nat.add_sub_of_le hj'.le]
      have hRe : R^i = R^j * R^(i-j) := by rw [← pow_add,Nat.add_sub_of_le hj'.le]
      rw [hKe,hRe]
      linarith only [hb]
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (choose_budget hi) (by positivity)

/-- A pointwise quotient estimate for the scaled derivatives through order four. -/
theorem quotient_bound {K H R A x : ℝ} {f g : ℝ → ℝ}
    (hK : 0 ≤ K) (hH : 1 ≤ H) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (hpos : 0 < g x)
    (hden : ∀ j : ℕ, j ≤ 4 → K^j * |iteratedDeriv j g x| ≤ H * R^j * g x)
    (hnum : ∀ j : ℕ, j ≤ 4 →
      K^j * |iteratedDeriv j (f*g) x| ≤ H * R^j * A * g x)
    (i : ℕ) (hi : i ≤ 4) :
    K^i * |iteratedDeriv i f x| ≤ (17*H)^(i+1) * R^i * A := by
  have hH' : 0 ≤ H := by linarith
  have hQ : 1 ≤ 17*H := by linarith
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have htail := scaled_product_tail (f := f) hK hH' hR hA hQ hpos hi hden
      (fun j hj => ih j hj (hj.le.trans hi))
    let t := ∑ j ∈ Finset.range i, (i.choose j:ℝ) * iteratedDeriv j f x *
      iteratedDeriv (i-j) g x
    have he : iteratedDeriv i f x * g x = iteratedDeriv i (f*g) x - t := by
      rw [iteratedDeriv_mul (hf.contDiffAt.of_le (SectionNine.small_order hi))
        (hg.contDiffAt.of_le (SectionNine.small_order hi)),Finset.sum_range_succ,
        Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero]
      exact (add_sub_cancel_left t _).symm
    apply le_of_mul_le_mul_right _ hpos
    rw [mul_assoc,← abs_of_pos hpos,← abs_mul,he,abs_of_pos hpos]
    have hb := (mul_le_mul_of_nonneg_left (abs_sub (iteratedDeriv i (f*g) x) t) (pow_nonneg hK i))
    rw [mul_add] at hb
    apply hb.trans
    have hl := (hnum i hi).trans (le_mul_of_one_le_left
      (by positivity) (one_le_pow₀ hQ : 1 ≤ (17*H)^i))
    rw [pow_succ]
    apply (add_le_add hl htail).trans_eq
    ring

end SectionFive.Scale
