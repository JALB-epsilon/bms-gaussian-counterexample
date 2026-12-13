import SiteRatios

/-!
# Frequency limit and its tails

From any level onwards the inverse grid sizes have sum 2/n. We derive
the limit and tail bounds by this identity. The constants here are
uniform in the level, so they also control derivatives on moving bands.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


lemma inverse_n_sum (ℓ : ℕ) :
    HasSum (fun i : ℕ => 1 / (S.n (i+ℓ):ℝ)) (2 / (S.n ℓ:ℝ)) := by
  have ht := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (1 / (S.n ℓ:ℝ))
  convert ht using 1
  · funext i
    rw [S.n_real,S.n_real,pow_add,one_div,one_div,inv_pow,mul_assoc,
      mul_inv,one_div]
  · ring

lemma n_inc_bound (ℓ : ℕ) :
    S.increment (ℓ+1) * (S.n ℓ:ℝ) ≤ 200000 * (S.N:ℝ)^(51/50:ℝ) * Real.log S.N := by
  have hn : 1 ≤ (S.N:ℝ) := by linarith [S.real_large]
  exact (S.inc_bounds ℓ).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (q_exponents ℓ).2)
      (by norm_num)) S.log_pos.le)

lemma inc_summable : Summable (fun i : ℕ => S.increment (i+1)) := by
  refine Summable.of_nonneg_of_le (fun i => (S.inc_pos i).le) ?_
    (((S.inverse_n_sum 0).mul_left (200000 * (S.N:ℝ)^(51/50:ℝ)*Real.log S.N)).summable)
  intro i
  simp only [Nat.add_zero,mul_one_div]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (S.n_pos i))).mpr (S.n_inc_bound i)

/-- Frequencies increase to the finite limit vInf. -/
theorem tendsto_v : Tendsto S.v atTop (𝓝 S.vInf) := by
  exact tendsto_const_nhds.add S.inc_summable.tendsto_sum_tsum_nat

lemma v_le_limit (ℓ : ℕ) : S.v ℓ ≤ S.vInf :=
  S.v_increases.monotone.ge_of_tendsto S.tendsto_v _

lemma vInf_one : 1 ≤ S.vInf := S.base_one.trans (S.v_le_limit 0)
lemma vInf_pos : 0 < S.vInf := zero_lt_one.trans_le S.vInf_one

lemma limit_sub (ℓ : ℕ) : S.vInf - S.v ℓ = ∑' i : ℕ, S.increment (i+ℓ+1) := by
  rw [vInf,v,← S.inc_summable.sum_add_tsum_nat_add ℓ]
  ring

lemma v_tail (ℓ : ℕ) {B : ℝ}
    (h : ∀ i, ℓ ≤ i → S.increment (i+1) * (S.n i:ℝ) ≤ B) :
    S.vInf - S.v ℓ ≤ 2*B / (S.n ℓ:ℝ) := by
  have hs := (S.inverse_n_sum ℓ).mul_left B
  have hi : Summable (fun i : ℕ => S.increment (i+ℓ+1)) :=
    S.inc_summable.comp_injective (i := fun i : ℕ => i+ℓ) (add_left_injective _)
  rw [S.limit_sub,show 2*B / (S.n ℓ:ℝ) = B*(2/(S.n ℓ:ℝ)) by ring,← hs.tsum_eq]
  refine hi.tsum_le_tsum ?_ hs.summable
  intro i
  rw [mul_one_div]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (S.n_pos _))).mpr (h _ (Nat.le_add_left _ _))

lemma scaled_v_tail (hS : S.Ready) (ℓ : ℕ) :
    2*π * (S.vInf - S.v ℓ) ≤ 128 * (S.N:ℝ)^(11/10:ℝ) / (S.n ℓ:ℝ) := by
  have h (i : ℕ) (_ : ℓ ≤ i) :
      S.increment (i+1) * (S.n i:ℝ) ≤ 32 / π * (S.N:ℝ)^(11/10:ℝ) := by
    rw [S.inc_eq]
    exact mul_le_mul_of_nonneg_left (hS.loss_le i) (by positivity)
  apply (mul_le_mul_of_nonneg_left (S.v_tail ℓ h) (by positivity : 0 ≤ 2*π)).trans_eq
  have hn : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos _)
  field_simp
  ring

theorem eventually_base (A : ℝ) : ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N → A ≤ S.v 0 := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,h⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (A+4)))
  refine ⟨N₀,fun S hS => ?_⟩
  rw [S.v_zero]
  nlinarith [h S.N hS,(abs_le.mp S.base_square).1,S.log_large]

end SectionFive.Scale
