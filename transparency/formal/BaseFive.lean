import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two numerical bounds used in the choice of base

The first bound limits the relative size of a character average when just
the final digit differs. The second retains half the lower bound on the
real part of a return rate. The equivalence concerns these particular
constants. It does not assert uniqueness of the base for other estimates.
-/

open Real

namespace BaseChoice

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

#print axioms BaseChoice.base_five_iff
