import Bilateral
import Mathlib.Tactic

/-!
# Finite trigonometric bands and Fejér truncation

Each band is a finite trigonometric polynomial. We evaluate its Fejér
mean using an exact quadrature on a cyclic group larger than its degree
plus the kernel degree. Positivity and the constant coefficient then
give the contraction on every band, uniformly in the truncation height.
-/

noncomputable section
namespace IntegerBands

open Finset SignedGrid Complex Filter
open scoped Topology ComplexConjugate

abbrev Seq := ℤ → ℂ

def wave (k : ℤ) (y : ℝ) := Complex.exp (2 * Real.pi * I * k * y)
def poly (s : Finset ℤ) (c : Seq) (y : ℝ) := ∑ k ∈ s, c k * wave k y

lemma wave_norm (k : ℤ) (y : ℝ) : ‖wave k y‖ = 1 := by
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * k * y) using 2
  unfold wave
  push_cast
  congr 1
  ring

variable {M : ℕ} [NeZero M]

lemma mode_zero (x : ZMod M) : mode 0 x = 1 := by simp [mode]
lemma mode_add (j k : ℤ) (x : ZMod M) : mode j x * mode k x = mode (j+k) x := by
  simpa [sub_eq_add_neg] using mode_mul j (-k) x

lemma wave_shift (k : ℤ) (y : ℝ) (x : ZMod M) :
    wave k (y + x.val / (M:ℝ)) = wave k y * mode k x := by
  rw [wave, wave, mode_formula, ← exp_add]
  push_cast
  congr 1
  ring

def weight (h : ℕ) (x : ZMod M) : ℝ := ‖∑ i ∈ range h, mode (i:ℤ) x‖^2

lemma weight_nonneg (h : ℕ) (x : ZMod M) : 0 ≤ weight h x := sq_nonneg _

lemma weight_expand (h : ℕ) (x : ZMod M) (k : ℤ) :
    (weight h x : ℂ) * mode k x =
      ∑ i ∈ range h, ∑ j ∈ range h, mode (k + (i:ℤ) - j) x := by
  rw [weight, Complex.sq_norm, ← Complex.mul_conj, map_sum, mul_comm _ (mode k x), ← mul_assoc]
  simp only [Finset.mul_sum, Finset.sum_mul, ← mode_neg, mode_add]
  simp only [sub_eq_add_neg]
  exact Finset.sum_comm

lemma weight_nonneg_mode {h k : ℕ} (hle : k+h ≤ M) :
    (∑ x : ZMod M, (weight h x : ℂ) * mode k x) = (M:ℂ) * ((h-k:ℕ):ℂ) := by
  have hi (i : ℕ) (hi : i ∈ range h) :
      (∑ j ∈ range h, ∑ x : ZMod M, mode ((k:ℤ) + i - j) x) =
      if i + k < h then (M : ℂ) else 0 := by
    rw [mem_range] at hi
    have eq (j : ℕ) (hj : j ∈ range h) :
        (∑ x : ZMod M, mode ((k:ℤ) + i - j) x) =
        if j = i + k then (M : ℂ) else 0 := by
      rw [mean_mode, mem_range] at *
      split_ifs with hd he he
      · rfl
      · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
        omega
      · exact False.elim (hd (by rw [show (k:ℤ)+i-j = 0 by omega]; simp))
      · rfl
    rw [sum_congr rfl eq, sum_ite_eq']
    simp only [mem_range]
  simp only [weight_expand]
  rw [sum_comm]
  simp_rw [show ∀ i : ℕ, (∑ x : ZMod M, ∑ j ∈ range h, mode ((k:ℤ)+i-j) x) =
    ∑ j ∈ range h, ∑ x : ZMod M, mode ((k:ℤ)+i-j) x from fun _ => sum_comm]
  have hh : (range h).filter (fun i => i+k < h) = range (h-k) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [sum_congr rfl hi, sum_ite, hh]
  simp [mul_comm]

lemma weight_mode (h : ℕ) (k : ℤ) (hle : k.natAbs+h ≤ M) :
    (∑ x : ZMod M, (weight h x : ℂ) * mode k x) =
      (M:ℂ) * ((h-k.natAbs:ℕ):ℂ) := by
  have hh := weight_nonneg_mode hle
  by_cases hk : 0 ≤ k
  · simpa [Int.natCast_natAbs, abs_of_nonneg hk] using hh
  have hc := congrArg (starRingEnd ℂ) hh
  simp only [map_sum, map_mul, conj_ofReal, ← mode_neg, Int.natCast_natAbs,
    abs_of_neg (lt_of_not_ge hk), neg_neg, map_natCast] at hc
  exact hc

lemma weight_sum (h : ℕ) : h ≤ M → (∑ x : ZMod M, weight h x) = (M:ℝ) * h := by
  intro hle
  have he := weight_mode (M:=M) h 0 (by simpa using hle)
  apply Complex.ofReal_injective
  simpa [mode_zero] using he

def fejer (h : ℕ) (k : ℤ) : ℝ := ((h - k.natAbs : ℕ):ℝ) / h
def project (h : ℕ) (u : Seq) (k : ℤ) : ℂ := fejer h k * u k

theorem project_tendsto (k : ℤ) : Tendsto (fun h : ℕ => fejer h k) atTop (𝓝 1) := by
  have ht : Tendsto (fun h : ℕ => 1 - (k.natAbs:ℝ) / h) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds (x := (k.natAbs:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop k.natAbs, eventually_gt_atTop (0:ℕ)] with h hk hh
  rw [fejer, Nat.cast_sub hk, sub_div, div_self (by positivity)]

lemma finite_modulus (s : Finset ℤ) (h : ℕ) :
    ∃ m : ℕ, 0 < m ∧ h ≤ m ∧ ∀ k ∈ s, k.natAbs+h ≤ m := by
  obtain ⟨m,hm⟩ := (s.image Int.natAbs).exists_le
  exact ⟨m+h+1, by omega, by omega, fun k hk => by
    have := hm _ (Finset.mem_image_of_mem _ hk)
    omega⟩

lemma evaluate_project (h : ℕ) (hh : 0 < h) (s : Finset ℤ)
    (hc : ∀ k ∈ s, k.natAbs+h ≤ M) (u : Seq) (y : ℝ) :
    (∑ x : ZMod M, (weight h x : ℂ) * poly s u (y + x.val / (M:ℝ))) =
      ((M:ℂ)*h) * poly s (project h u) y := by
  unfold poly
  simp only [Finset.mul_sum, wave_shift]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k hk
  simp_rw [show ∀ x : ZMod M, (weight h x : ℂ) * (u k * (wave k y * mode k x)) =
    (u k * wave k y) * ((weight h x : ℂ)*mode k x) from fun _ => by ring]
  rw [← Finset.mul_sum, weight_mode _ _ (hc _ hk), project, fejer]
  push_cast
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  simp only [div_eq_mul_inv]
  linear_combination - (M:ℂ) * ((h-k.natAbs:ℕ):ℂ) * u k * wave k y * (mul_inv_cancel₀ hn)

theorem project_bound (h : ℕ) (hh : 0 < h) {s : Finset ℤ} {u : Seq} {R : ℝ}
    (hbound : ∀ y, ‖poly s u y‖ ≤ R) (y : ℝ) : ‖poly s (project h u) y‖ ≤ R := by
  obtain ⟨m,hm,hhm,hk⟩ := finite_modulus s h
  letI : NeZero m := ⟨hm.ne'⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ) * h)
  calc
    _ = ‖((m:ℂ)*h) * poly s (project h u) y‖ := by simp
    _ ≤ ∑ x : ZMod m, weight h x * R := by
      rw [← evaluate_project h hh s hk]
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro x _
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg h x)]
      exact mul_le_mul_of_nonneg_left (hbound _) (weight_nonneg _ _)
    _ = _ := by rw [← Finset.sum_mul, weight_sum _ hhm]

/-- Each coefficient is bounded by the sup norm of its finite band. -/
lemma coefficient_bound {s : Finset ℤ} {u : Seq} {R : ℝ}
    (hb : ∀ y, ‖poly s u y‖ ≤ R) {k : ℤ} (hk : k ∈ s) : ‖u k‖ ≤ R := by
  obtain ⟨M,hM,_,hsize⟩ := finite_modulus s (k.natAbs + 1)
  letI : NeZero M := ⟨hM.ne'⟩
  have he (x : ZMod M) : poly s u (x.val / (M:ℝ)) = ∑ i ∈ s, u i * mode i x := by
    simp only [poly]
    refine sum_congr rfl (fun i _ => congrArg (u i * ·) ?_)
    simpa [wave] using wave_shift i 0 x
  have hid : ∑ x : ZMod M, poly s u (x.val / (M:ℝ)) * mode (-k) x = (M:ℂ) * u k := by
    simp_rw [he, Finset.sum_mul, mul_assoc, mode_mul]
    rw [sum_comm]
    have h (i : ℤ) (hi : i ∈ s) :
        ∑ x : ZMod M, u i * mode (i - k) x = if i = k then (M:ℂ)*u i else 0 := by
      have hd : (M:ℤ) ∣ i-k ↔ i = k := by
        have := hsize _ hi
        constructor
        · intro hdiv
          exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega))
        · intro hi'
          simp [hi']
      rw [← Finset.mul_sum, mean_mode]
      simp only [hd]
      split <;> ring
    rw [sum_congr rfl h, sum_ite_eq', if_pos hk]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < M)
  calc
    _ = ‖(M:ℂ)*u k‖ := by simp
    _ ≤ ∑ _x : ZMod M, R := by
      rw [← hid]
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro x _
      have hm : ‖mode (-k) x‖ = 1 := by
        have hv := wave_shift (-k) 0 x
        rw [zero_add, show wave (-k) 0 = 1 by simp [wave], one_mul] at hv
        rw [← hv, wave_norm]
      rw [norm_mul, hm, mul_one]
      exact hb _
    _ = _ := by simp

end IntegerBands

