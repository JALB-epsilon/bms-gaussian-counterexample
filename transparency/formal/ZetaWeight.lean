import SiteWeights
import SiteRatios
import Mathlib.NumberTheory.ZetaValues

/-!
# The inverse-square normalization in Section 5

The signed sites omit multiples of the base b. Pairing opposite integers gives
a factor of two. Reindexing the omitted terms by m ↦ bm gives the factor
b⁻². The base-five value fixes the weight of the first grid.
-/

open AtomicMellin (Sites)
open SectionFive (Scale)
open SectionFive.Scale (Wstar)
open scoped Real PNat

noncomputable section
namespace ZetaWeight

private def weight (m : ℤ) : ℝ := 1 / (m : ℝ)^2

private lemma summable_weight : Summable weight :=
  Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))

private lemma signed_sum :
    (∑' m : ℤ, weight m) = 2 * ∑' n : ℕ+, 1 / (n : ℝ)^2 := by
  have he : Function.Even weight := fun m => by simp [weight]
  simpa [weight, two_smul, two_mul] using
    tsum_int_eq_zero_add_two_mul_tsum_pnat he summable_weight

private lemma multiples_sum {b : ℤ} (hb : b ≠ 0) :
    (∑' m : {m : ℤ // b ∣ m}, weight m.val) =
      (1 / (b : ℝ)^2) * ∑' m : ℤ, weight m := by
  let e : ℤ ≃ {m : ℤ // b ∣ m} := Equiv.ofBijective
    (fun k => ⟨b*k, dvd_mul_right _ _⟩) (by
      constructor
      · intro k l h
        exact mul_left_cancel₀ hb (congrArg Subtype.val h)
      · rintro ⟨m,k,hk⟩
        exact ⟨k,Subtype.ext hk.symm⟩)
  rw [← e.tsum_eq (fun m => weight m.val), ← tsum_mul_left]
  apply tsum_congr
  intro k
  change weight (b*k) = _
  simp [weight, mul_pow]
  ring

/-- Omit all multiples of the block base, including when the base is composite. -/
theorem signed_weight {b : ℤ} (hb : b ≠ 0) :
    (∑' m : Sites b, 1 / (m.val : ℝ)^2) =
      2 * (1 - 1 / (b : ℝ)^2) * ∑' n : ℕ+, 1 / (n : ℝ)^2 := by
  have hs := summable_weight.tsum_subtype_add_tsum_subtype_compl {m : ℤ | b ∣ m}
  change (∑' m : {m : ℤ // b ∣ m}, weight m.val) +
    (∑' m : Sites b, weight m.val) = ∑' m : ℤ, weight m at hs
  rw [multiples_sum hb, signed_sum] at hs
  change (∑' m : Sites b, weight m.val) = _
  rw [eq_sub_of_add_eq' hs]
  ring

/-- Removing the multiples of five from both signs of the zeta series. -/
theorem Wstar_eq_zeta_two :
    Wstar = 2 * (1 - (5 : ℝ)^(-2 : ℤ)) * ∑' n : ℕ+, 1 / (n : ℝ)^2 := by
  unfold Wstar
  simpa [zpow_neg, one_div] using signed_weight (b := 5) (by norm_num)

/-- The project normalization evaluated by the Basel identity. -/
theorem Wstar_eq_pi_sq : Wstar = 8 * π^2 / 25 := by
  have hz : (∑' n : ℕ+, 1 / (n : ℝ)^2) = π^2 / 6 := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => 1 / (n : ℝ)^2)]
    simpa using hasSum_zeta_two.summable.tsum_eq_zero_add.symm.trans hasSum_zeta_two.tsum_eq
  rw [Wstar_eq_zeta_two, hz]
  norm_num
  ring

/-- The first grid has half of the full signed-site weight. -/
theorem W_zero_eq_pi_sq (S : Scale) : S.W 0 = 4 * π^2 / 25 := by
  rw [S.W_zero, Wstar_eq_pi_sq]
  ring

#print axioms signed_weight
#print axioms Wstar_eq_zeta_two
#print axioms Wstar_eq_pi_sq
#print axioms W_zero_eq_pi_sq

end ZetaWeight
