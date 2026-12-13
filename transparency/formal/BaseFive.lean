import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Digits, character averages and the choice of base

The digit count and the branching argument both require b ≥ 3.
The finite Fourier average controls how much of a change reaches
a neighboring class. The two numerical bounds in the paper select five.
-/

open Real

namespace BaseChoice

/-- The frequency b^g clears every denominator at depth r ≤ g. -/
theorem phase_alignment {b : ℕ} (hb : 2 ≤ b) {g r : ℕ} (hr : r ≤ g) (m : ℤ) :
    ∃ k : ℤ, (b : ℝ) ^ g * (m / (b : ℝ) ^ r) = (k : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  refine ⟨(b : ℤ) ^ d * m, ?_⟩
  have h : (b : ℝ) ≠ 0 := by positivity
  push_cast
  rw [pow_add]
  field_simp

/-- A choice of the first summand x determines the other summand r - x.
Both must have nonzero digits. At base two the count for r = 1 is zero. -/
theorem two_jump_digits (b : ℕ) [NeZero b] (r : ZMod b) :
    (Finset.univ.filter (fun x : ZMod b => x ≠ 0 ∧ r - x ≠ 0)).card =
      if r = 0 then b - 1 else b - 2 := by
  have h : Finset.univ.filter (fun x : ZMod b => x ≠ 0 ∧ r - x ≠ 0) =
      (Finset.univ.erase 0).erase r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true, ne_eq, sub_eq_zero]
    rw [eq_comm (a := r), and_comm]
  rw [h]
  split
  next hr =>
    subst r
    rw [Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
  next hr =>
    rw [Finset.card_erase_of_mem (by simp [hr]),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega

/-- Every target digit is the sum of two nonzero digits exactly from base three onward. -/
theorem two_jump_coverage {b : ℕ} [NeZero b] (hb : 2 ≤ b) :
    (∀ r : ZMod b, ∃ u v : ZMod b, u ≠ 0 ∧ v ≠ 0 ∧ u + v = r) ↔ 3 ≤ b := by
  have pos (r : ZMod b) : (∃ u v : ZMod b, u ≠ 0 ∧ v ≠ 0 ∧ u + v = r) ↔
      0 < (if r = 0 then b - 1 else b - 2) := by
    rw [← two_jump_digits b r, Finset.card_pos]
    constructor
    · rintro ⟨u, v, hu, hv, rfl⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, by simpa using hv⟩⟩
    · rintro ⟨u, hu⟩
      obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hu).2
      exact ⟨u, r - u, hu, hv, add_sub_cancel _ _⟩
  simp_rw [pos]
  constructor
  · intro h
    by_contra h'
    have : b = 2 := by omega
    subst b
    simpa using h 1
  · intro h r
    split <;> omega

/-- The parent and two children must have distinct next digits. -/
theorem three_continuations (b : ℕ) : Nonempty (Fin 3 ↪ Fin b) ↔ 3 ≤ b := by
  simp [Function.Embedding.nonempty_iff_card_le]

/-- Grouping k digits at a time leaves the same set of real fractions. -/
theorem grouped_fractions {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    {x : ℝ | ∃ (m : ℤ) (s : ℕ), x = m / ((↑(q ^ k) : ℝ) ^ s)} =
    {x : ℝ | ∃ (m : ℤ) (r : ℕ), x = m / (q : ℝ) ^ r} := by
  ext x
  constructor
  · rintro ⟨m, s, rfl⟩
    exact ⟨m, k * s, by rw [Nat.cast_pow, pow_mul]⟩
  · rintro ⟨m, r, rfl⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left r hk)
    refine ⟨m * (q : ℤ) ^ d, r, ?_⟩
    have h : (q : ℝ) ≠ 0 := by positivity
    push_cast
    rw [← pow_mul, hd, pow_add]
    field_simp

/-- One step of the additive character of frequency y at modulus n. -/
noncomputable def root (n : ℕ) (y : ℤ) : ℂ :=
  Complex.exp (↑(2 * π * y / (n : ℝ) : ℝ) * Complex.I)

private theorem root_sum {n : ℕ} (hn : 0 < n) (y : ℤ) :
    (∑ u ∈ Finset.range n, root n y ^ u) = if (n : ℤ) ∣ y then (n : ℂ) else 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have unit : root n y ^ n = 1 := by
    rw [root, ← Complex.exp_nat_mul]
    convert Complex.exp_int_mul_two_pi_mul_I y using 2
    push_cast
    field_simp
  have eq : root n y = 1 ↔ (n : ℤ) ∣ y := by
    rw [root, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast at ha
      field_simp [Complex.I_ne_zero] at ha
      exact_mod_cast ha
    rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    push_cast
    field_simp
  split
  next h => simp [eq.mpr h]
  next h => rw [geom_sum_eq (mt eq.mp h), unit, sub_self, zero_div]

/-- At depth s + 1, removing the multiples of b from all residues gives
the sum over numerators indivisible by b. The calculation works for blocks. -/
theorem digit_sum {b : ℕ} (hb : 2 ≤ b) (s : ℕ) (y : ℤ) :
    (∑ u ∈ (Finset.range (b ^ (s + 1))).filter (fun u => ¬b ∣ u),
      root (b ^ (s + 1)) y ^ u) =
      (if (b : ℤ) ^ (s + 1) ∣ y then (b : ℂ) ^ (s + 1) else 0) -
      (if (b : ℤ) ^ s ∣ y then (b : ℂ) ^ s else 0) := by
  have hpos : 0 < b := by omega
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have step : root (b ^ (s + 1)) y ^ b = root (b ^ s) y := by
    rw [root, root, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  have small : (∑ u ∈ (Finset.range (b ^ (s + 1))).filter (fun u => b ∣ u),
      root (b ^ (s + 1)) y ^ u) = ∑ v ∈ Finset.range (b ^ s), root (b ^ s) y ^ v := by
    symm
    refine Finset.sum_bij (fun v _ => b * v) ?_ ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hv) hpos),
        dvd_mul_right _ _⟩
    · intro v _ w _ eq
      exact Nat.eq_of_mul_eq_mul_left hpos eq
    · intro u hu
      obtain ⟨hu, v, rfl⟩ := Finset.mem_filter.mp hu
      refine ⟨v, Finset.mem_range.mpr ?_, rfl⟩
      rw [Finset.mem_range, pow_succ'] at hu
      exact lt_of_mul_lt_mul_left' hu
    · intro v _
      rw [pow_mul, step]
  have pieces := Finset.sum_filter_add_sum_filter_not (Finset.range (b ^ (s + 1)))
    (fun u => b ∣ u) (fun u => root (b ^ (s + 1)) y ^ u)
  rw [small, root_sum (by positivity), root_sum (by positivity)] at pieces
  push_cast at pieces
  exact eq_sub_of_add_eq' pieces

/-- The signed multiplier when the first s digits agree and the next one differs. -/
theorem last_digit {b : ℕ} (hb : 2 ≤ b) (s : ℕ) (y : ℤ)
    (hmatch : (b : ℤ) ^ s ∣ y) (differs : ¬ (b : ℤ) ^ (s+1) ∣ y) :
    (∑ u ∈ (Finset.range (b ^ (s + 1))).filter (fun u => ¬ b ∣ u),
      root (b ^ (s + 1)) y ^ u) / (((b : ℂ) - 1) * (b : ℂ) ^ s) =
      -1 / ((b : ℂ) - 1) := by
  rw [digit_sum hb, if_neg differs, if_pos hmatch, zero_sub]
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast show b ≠ 0 by omega
  rw [neg_div, neg_div, mul_comm, div_mul_eq_div_div, div_self (pow_ne_zero _ hb')]


/-- A last-digit mismatch reduces the absolute value precisely from base three onward. -/
theorem mismatch_contracts {b : ℕ} (hb : 2 ≤ b) :
    |(-1 : ℝ) / ((b : ℝ) - 1)| < 1 ↔ 3 ≤ b := by
  have h : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : 0 < (b : ℝ) - 1 := by linarith
  rw [abs_div, abs_neg, abs_one, abs_of_pos hpos, div_lt_iff₀ hpos, one_mul]
  have : 1 < (b : ℝ) - 1 ↔ 2 < (b : ℝ) := by constructor <;> intro <;> linarith
  rw [this]
  exact_mod_cast (Iff.rfl : 2 < b ↔ 3 ≤ b)

/-- The two numerical bounds in Appendix A single out five. -/
theorem base_five_iff {b : ℕ} (hb : 2 ≤ b) :
    (1 / ((b : ℝ) - 1) ≤ 1 / 4 ∧
      1 / 4 < (1 - Real.cos (2 * π / (b : ℝ))) / 2) ↔ b = 5 := by
  constructor
  · rintro ⟨hs, hr⟩
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hp : 0 < (b : ℝ) - 1 := by linarith
    have lo : (5 : ℝ) ≤ b := by
      have h := (div_le_iff₀ hp).mp hs
      linarith
    have hi : (b : ℝ) < 6 := by
      by_contra! h
      have hu : 2 * π / (b : ℝ) ≤ π / 3 := by
        apply (div_le_iff₀ (show (0 : ℝ) < b by linarith)).mpr
        nlinarith [Real.pi_pos]
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi
        (show 0 ≤ 2 * π / (b : ℝ) by positivity) (show π / 3 ≤ π by linarith [Real.pi_pos]) hu
      rw [Real.cos_pi_div_three] at hc
      linarith
    have h₅ : 5 ≤ b := by exact_mod_cast lo
    have h₆ : b < 6 := by exact_mod_cast hi
    omega
  · rintro rfl
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi
        (show 0 ≤ π / 3 by positivity)
        (show 2 * π / 5 ≤ π by linarith [Real.pi_pos])
        (show π / 3 < 2 * π / 5 by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at h
    norm_num
    linarith

end BaseChoice

#print axioms BaseChoice.phase_alignment
#print axioms BaseChoice.two_jump_digits
#print axioms BaseChoice.two_jump_coverage
#print axioms BaseChoice.three_continuations
#print axioms BaseChoice.grouped_fractions
#print axioms BaseChoice.digit_sum
#print axioms BaseChoice.last_digit
#print axioms BaseChoice.mismatch_contracts
#print axioms BaseChoice.base_five_iff
