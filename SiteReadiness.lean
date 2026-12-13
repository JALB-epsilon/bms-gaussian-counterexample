import SiteFrequencies

/-!
# Simultaneous large-scale inequalities

One comparison of log N with N^(1/2000) implies all scalar requirements
of Sections 5–7. The threshold is uniform in the number of levels and
does not depend on the Mellin exponent or on the sign choices.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


def Tame : Prop := 10000000 * Real.log S.N ≤ (S.N:ℝ)^(1/2000:ℝ)

theorem eventually_tame : ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N → S.Tame := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2000)).bound
    (by norm_num : (0:ℝ) < 1/10000000)
  obtain ⟨N₀,hN⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨N₀,fun S hS => ?_⟩
  have h' := hN S.N hS
  simp only [Real.norm_eq_abs,abs_of_pos S.log_pos,
    abs_of_pos (Real.rpow_pos_of_pos S.real_pos (1/2000))] at h'
  unfold Tame
  linarith

lemma N_one : 1 ≤ (S.N:ℝ) := by linarith [S.real_large]

lemma rpow_mono {u v : ℝ} (huv : u ≤ v) : (S.N:ℝ)^u ≤ (S.N:ℝ)^v :=
  Real.rpow_le_rpow_of_exponent_le S.N_one huv

lemma rpow_ge_one {u : ℝ} (hu : 0 ≤ u) : 1 ≤ (S.N:ℝ)^u :=
  Real.one_le_rpow S.N_one hu

lemma base_small (h : S.Tame) : S.v 0 ≤ (S.N:ℝ)^(1/1000:ℝ) / 2 := by
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) S.log_pos.le) h 2
  rw [← Real.rpow_mul_natCast S.real_pos.le,Nat.cast_ofNat,
    show (1/2000:ℝ)*2 = 1/1000 by norm_num] at hsq
  rw [S.v_zero]
  nlinarith [S.log_large,(abs_le.mp S.base_square).2]

lemma inc_small (h : S.Tame) (ℓ : ℕ) :
    S.increment (ℓ+1) * (S.n ℓ:ℝ) ≤ (S.N:ℝ)^(qExponent ℓ + 1/1000:ℝ) / 4 := by
  have hc := le_trans h (S.rpow_mono (v := 1/1000) (by norm_num))
  have hc' : 800000 * Real.log S.N ≤ (S.N:ℝ)^(1/1000:ℝ) := by linarith [S.log_pos]
  rw [Real.rpow_add S.real_pos]
  linarith [(S.inc_bounds ℓ).2,
    mul_le_mul_of_nonneg_left hc' (Real.rpow_nonneg S.real_pos.le (qExponent ℓ))]

lemma loss_small (h : S.Tame) (ℓ : ℕ) :
    S.loss ℓ ≤ (S.N:ℝ)^(11/10:ℝ) := by
  have hc : 18000 * Real.log S.N ≤ (S.N:ℝ)^(1/2000:ℝ) := by
    unfold Tame at h
    linarith [S.log_pos]
  have he : qExponent ℓ + 1/2000 ≤ 11/10 := by linarith [(q_exponents ℓ).2]
  apply le_trans _ (S.rpow_mono he)
  rw [Real.rpow_add S.real_pos]
  linarith [(S.loss_bounds ℓ).2,mul_le_mul_of_nonneg_right (S.q_bounds ℓ).2 S.log_pos.le,
    mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg S.real_pos.le (qExponent ℓ))]

lemma limit_small (h : S.Tame) : S.vInf ≤ (S.N:ℝ)^(1/25:ℝ) := by
  have he (i : ℕ) (_ : 0 ≤ i) :
      S.increment (i+1) * (S.n i:ℝ) ≤ (S.N:ℝ)^(51/50+1/1000:ℝ) / 4 :=
    (S.inc_small h i).trans (div_le_div_of_nonneg_right
      (S.rpow_mono (add_le_add_left (q_exponents i).2 _)) (by norm_num))
  have hh := S.v_tail 0 he
  rw [S.n_zero,show (51/50+1/1000:ℝ) = (21/1000:ℝ)+1 by norm_num,
    Real.rpow_add_one S.real_pos.ne'] at hh
  have hp := S.real_pos
  field_simp at hh
  linarith [S.base_small h,
    S.rpow_mono (by norm_num : (1/1000:ℝ) ≤ 1/25),
    S.rpow_mono (by norm_num : (21/1000:ℝ) ≤ 1/25)]

lemma first_bound (h : S.Tame) : 1 ≤ S.increment 1 ∧
    S.increment 1 ≤ (S.N:ℝ)^(3/100:ℝ) := by
  have hu := S.inc_small h 0
  have hl := (S.inc_bounds 0).1
  rw [S.n_zero,qExponent,show (51/50+1/1000:ℝ) = (21/1000:ℝ)+1 by norm_num,
    Real.rpow_add_one S.real_pos.ne'] at hu
  rw [S.n_zero,qExponent,show (51/50:ℝ) = (1/50:ℝ)+1 by norm_num,
    Real.rpow_add_one S.real_pos.ne'] at hl
  constructor
  · refine le_of_mul_le_mul_right ?_ S.real_pos
    have he := mul_le_mul (S.rpow_ge_one (by norm_num : (0:ℝ) ≤ 1/50))
      (show 1 ≤ Real.log S.N by linarith [S.log_large]) zero_le_one
      (Real.rpow_nonneg S.real_pos.le _)
    linarith [mul_le_mul_of_nonneg_right he S.real_pos.le]
  · refine le_trans (b := (S.N:ℝ)^(21/1000:ℝ)) ?_ (S.rpow_mono (by norm_num))
    apply le_of_mul_le_mul_right _ S.real_pos
    linarith [mul_nonneg (Real.rpow_nonneg S.real_pos.le (21/1000)) S.real_pos.le]

lemma second_bound (h : S.Tame) : (S.N:ℝ)^(-(2/5):ℝ) ≤ S.increment 2 ∧
    S.increment 2 ≤ (S.N:ℝ)^(-(39/100):ℝ) := by
  have hu := S.inc_small h 1
  have hl := (S.inc_bounds 1).1
  have hn : (S.n 1:ℝ) = 2*S.N := by rw [S.n_real,pow_one]
  rw [hn,qExponent,show (3/5+1/1000:ℝ) = (-(399/1000):ℝ)+1 by norm_num,
    Real.rpow_add_one S.real_pos.ne'] at hu
  rw [hn,qExponent,show (3/5:ℝ) = (-(2/5):ℝ)+1 by norm_num,
    Real.rpow_add_one S.real_pos.ne'] at hl
  constructor
  · apply le_of_mul_le_mul_right _ S.real_pos
    have hd := mul_nonneg (Real.rpow_nonneg S.real_pos.le (-(2/5))) S.real_pos.le
    linarith [mul_le_mul_of_nonneg_left S.log_large hd]
  · refine le_trans (b := (S.N:ℝ)^(-(399/1000):ℝ)) ?_ (S.rpow_mono (by norm_num))
    apply le_of_mul_le_mul_right _ S.real_pos
    linarith [mul_nonneg (Real.rpow_nonneg S.real_pos.le (-(399/1000))) S.real_pos.le]

lemma later_bound (h : S.Tame) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    0 ≤ S.increment ℓ ∧ S.increment ℓ ≤ (S.n ℓ:ℝ)^(-(79/100):ℝ) := by
  obtain _|i := ℓ
  · omega
  refine ⟨(S.inc_pos i).le,?_⟩
  have hn : 0 < (S.n (i+1):ℝ) := Nat.cast_pos.mpr (S.n_pos _)
  apply le_of_mul_le_mul_right _ hn
  rw [← Real.rpow_add_one hn.ne']
  have hq : qExponent i ≤ 1/5 := by
    match i with
    | 0 | 1 => omega
    | 2 | _+3 => norm_num [qExponent]
  have he : qExponent i + 1/1000 ≤ -(79/100)+1 := by linarith
  have hb := (S.rpow_mono he).trans (Real.rpow_le_rpow S.real_pos.le
    (Nat.cast_le.mpr (S.n_large (i+1))) (by norm_num))
  refine le_trans ?_ hb
  rw [S.n_succ,Nat.cast_mul,Nat.cast_ofNat]
  linarith [S.inc_small h i,Real.rpow_nonneg S.real_pos.le (qExponent i + 1/1000)]

/-- The simultaneous bounds hold for every power of two beyond one threshold. -/
theorem eventually_ready : ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N → S.Ready := by
  obtain ⟨N₀,hN⟩ := eventually_tame
  refine ⟨N₀,fun S hS => ?_⟩
  have h := hN S hS
  refine ⟨S.U_bound.1,?_,S.base_one,?_,fun ℓ => (S.v_le_limit ℓ).trans
    (S.limit_small h), S.limit_small h,S.first_bound h,S.second_bound h,
    fun _ hℓ => S.later_bound h hℓ,S.loss_small h⟩
  · have hc := le_trans h (S.rpow_mono (v := 1/1000) (by norm_num))
    linarith [S.U_bound.2,S.log_pos]
  · linarith [S.base_small h,S.base_one]

end SectionFive.Scale
