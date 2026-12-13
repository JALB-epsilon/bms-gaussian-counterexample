import SideContraction
import ThreeEstimates

/-!
# The side interval lemma

Choose the displacement radius first, the carrier frequency second and
the scale last. All choices are uniform in the admissible residue data and
the required sequence of real moments.
-/

namespace AbsoluteMoment.Atomic.Side

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section

variable {s K n k : ℕ} {σ C M c D R : ℝ} {r : Seq} {z : ℤ → ℂ}

theorem target_small (hσ : 4 ≤ σ) (hn : 0 < n)
    (hr : |r n| ≤ 1/σ^(9*n)) :
    |r n / (1/σ^4)^n| ≤ 1/σ * (3/4)^n := by
  have ha : 1 ≤ σ := by linarith
  have h0 : 0 < σ := by linarith
  rw [abs_div, abs_of_pos (by positivity : 0 < (1/σ^4)^n)]
  calc
    _ ≤ 1/σ^(9*n) / (1/σ^4)^n :=
      div_le_div_of_nonneg_right hr (by positivity)
    _ = 1/σ^(5*n) := by
      rw [show 9*n = 4*n + 5*n by omega,pow_add,pow_mul σ 4,div_pow,one_pow]
      field_simp
    _ ≤ 1/σ^(1+n) := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ ha (by omega))
    _ = 1/σ * (1/σ)^n := by rw [pow_add,pow_one,div_pow,one_pow];field_simp
    _ ≤ _ := by
      have hh : 1/σ ≤ 3/4 := (div_le_iff₀ h0).mpr (by linarith)
      gcongr

theorem target_estimate (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {σ : ℝ} {r : Seq} {n : ℕ},
    4 ≤ σ → 0 < n → |r n| ≤ 1/σ^(9*n) →
    weight k n * |r n / (1/σ^4)^n| ≤ C/σ := by
  obtain ⟨M,hM,bM⟩ := power_geometric_bound k
  refine ⟨2^k*M,by positivity,?_⟩
  intro σ r n hσ hn hr
  have h0 : 0 < σ := by linarith
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (2*(n:ℝ))^k * (1/σ * (3/4)^n) := by
      apply mul_le_mul _ (target_small hσ hn hr) (abs_nonneg _) (by positivity)
      unfold weight
      gcongr
      linarith
    _ = (2^k/σ) * ((n:ℝ)^k * (3/4)^n) := by ring
    _ ≤ (2^k/σ) * M := mul_le_mul_of_nonneg_left (bM n) (by positivity)
    _ = _ := by ring

theorem raw_estimate (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ {K : ℕ} {σ : ℝ} {z : ℤ → ℂ} {n : ℕ}, 0 < K → 4 ≤ σ →
      (∀ q, ‖z q‖ ≤ 1) → 0 < n →
      weight k n * |(raw K σ z 0 n).re| ≤ C/rate K := by
  obtain ⟨M,hM,bM⟩ := baseline_estimate k hk
  refine ⟨weightSum*M,mul_pos weightSum_pos hM,?_⟩
  intro K σ z n hK hσ hz hn
  have hA := rate_pos hK
  have hw := weight_pos k n
  have h : ‖raw K σ z 0 n‖ ≤ weightSum * (M / (rate K * weight k n)) := by
    unfold raw
    rw [profile_zero]
    apply tsum_of_norm_bounded (summable_wtQ.hasSum.mul_right _)
    · intro q
      rw [norm_mul]
      exact mul_le_mul (coeff_norm_le hz n q)
        (bM _ _ _ (rate_ge_one hK) (arg_le hσ q) hn) (norm_nonneg _) (wtQ_pos _).le
  apply (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h) hw.le).trans
  exact le_of_eq (by field_simp)

def reserve := ∑' n : ℕ, 1 / weight 2 n

theorem reserve_pos : 0 < reserve := by
  exact (one_div_pos.mpr (weight_pos _ _)).trans_le
    (summable_reserve.le_tsum 0 (fun n _ => (one_div_pos.mpr (weight_pos _ _)).le))

theorem size_from_reserve (ha : ∀ n, weight (s+2) n * ‖r n‖ ≤ D) :
    Size s r (D * reserve) := by
  apply Size.of_summable (summable_reserve.mul_left D)
  · rw [tsum_mul_left]
    exact le_rfl
  intro n
  have hh := ha n
  rw [show weight (s+2) n = weight s n * weight 2 n by simp [weight,pow_add]] at hh
  rw [mul_one_div,le_div_iff₀ (weight_pos _ _),mul_right_comm]
  exact hh


theorem update_small (s : ℕ) (hc : 0 < c) :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {K : ℕ} {σ : ℝ} {z : ℤ → ℂ} {r : Seq},
      0 < K → 4 ≤ σ → (∀ q, ‖z q‖ ≤ 1) → (∀ n, c ≤ diagQ z n) →
      (∀ n : ℕ, 0 < n → |r n| ≤ 1/σ^(9*n)) →
      Size s (update K σ z r 0) (M/rate K + C/σ) := by
  obtain ⟨M,hM,bM⟩ := raw_estimate (s+2) (by omega)
  obtain ⟨C,hC,bC⟩ := target_estimate (s+2)
  have hP := reserve_pos
  refine ⟨4/c*M*reserve,4/c*C*reserve,by positivity,by positivity,?_⟩
  intro K σ z r hK hσ hz hl hr
  have hA := rate_pos hK
  have h0 : 0 < σ := by linarith
  rw [show 4/c*M*reserve/rate K + 4/c*C*reserve/σ =
      (4/c * (C/σ + M/rate K)) * reserve by ring]
  apply size_from_reserve
  intro n
  by_cases hn : n=0
  · simp only [hn,update,if_true,norm_zero,mul_zero]
    positivity
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hl' := hc.trans_le (hl n)
  have hd : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hw := weight_pos (s+2) n
  rw [update,if_neg hn,Pi.zero_apply,zero_add,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<4/diagQ z n),abs_div,
    show |(n:ℝ)|=(n:ℝ) by simp,mul_left_comm]
  apply mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hc (hl n)) _
    (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hd) hw.le).trans
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hw.le).trans
  rw [mul_add]
  exact add_le_add (bC hσ hn' (hr n hn')) (bM hK hσ hz hn')

theorem choose_rate (hR : 0 < R) (hM : 0 < M) :
    ∃ K : ℕ, 0 < K ∧ M/rate K ≤ R/4 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (M/(R/4))
  have h : 0 < K := by exact_mod_cast (lt_trans (by positivity : (0:ℝ)<M/(R/4)) hK)
  refine ⟨K,h,(div_le_iff₀ (rate_pos h)).mpr ?_⟩
  have hh : (K:ℝ) ≤ rate K := by
    unfold rate
    nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α:=ℝ) K]
  exact (div_le_iff₀' (by positivity)).mp (hK.le.trans hh)

theorem eventual_div_small (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ σ : ℝ in atTop, C/σ ≤ r := by
  filter_upwards [eventually_ge_atTop (C/r),eventually_ge_atTop (1:ℝ)] with σ hσ h
  exact (div_le_iff₀ (by linarith : 0 < σ)).mpr ((div_le_iff₀' hr).mp hσ)


/-- One compact profile solves all integer equations. -/
theorem side_lemma (B : ℕ) : Construction.SideLemma B := by
  let s := B+1
  obtain ⟨R,hR,hrdy⟩ := small_ball
  obtain ⟨c,hc,hdiag⟩ := diagQ_uniform
  obtain ⟨M,C,hM,_,hsmall⟩ := update_small s hc
  obtain ⟨K,hK,hK'⟩ := choose_rate hR hM
  obtain ⟨H,_,hh⟩ := inner_budget s
  obtain ⟨T,_,ht⟩ := time_budget s
  obtain ⟨P,hP,bP⟩ := profile_decay (s:=s) (B:=B) hrdy (rate_ge_one hK) le_rfl
  refine ⟨P,hP,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),
    eventual_div_small C (show 0 < R/4 by positivity),
    eventual_div_small (T + motionCost s K H * R) (show (0:ℝ) < 1/2 by norm_num),
    eventual_div_small (lipCost s K c H T R) (show (0:ℝ)<1/2 by norm_num)]
    with σ hσ hC hι hL
  intro z h0 hz r hr
  have hdiag' := hdiag z h0 hz
  have hs : 1 ≤ s := by unfold s;omega
  have hι' : 1/σ * (T + motionCost s K H * R) ≤ 1/2 := by
    rwa [one_div,inv_mul_eq_div]
  have hb := (hsmall hK hσ hz hdiag' hr).mono (show M/rate K + C/σ ≤ R/2 by linarith)
  have hready {a : Seq} (ha : Size s a R) : Ready (rate K) a :=
    hrdy hs (rate_ge_one hK) ha
  obtain ⟨a,ha,hfix⟩ := fixed_point (update K σ z r) hR.le hb
    (fun _ _ _ sa sb sd => update_contracts hσ hK hz (hready sa) (hready sb)
      sa sb sd hh ht hι' hc hdiag' hL r)
  exact ⟨profile (rate K) a, (hready ha).prof_cont, (hready ha).support,
    bP a ha, fun n hn => update_solution hσ hz (hready ha) r hfix hn
      (hc.trans_le (hdiag' n))⟩

#print axioms side_lemma

end
end AbsoluteMoment.Atomic.Side

