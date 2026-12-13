import SiteScale

/-!
# Depth losses and summable sampling weights

For J ≥ N^200, each logarithmic depth increment costs at most N^(-191).
In particular the factor ρ^(-(Dℓ+2)) is bounded by nℓ^(1/100).
This is enough to sum the sample weights over both signs and all grids.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


variable {J : ℝ}

lemma J_pos (hJ : (S.N:ℝ)^200 ≤ J) : 0 < J := (pow_pos S.real_pos _).trans_le hJ

lemma n_one (ℓ : ℕ) : 1 ≤ (S.n ℓ : ℝ) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (S.n_large ℓ)
  linarith [S.real_large]

lemma log_two_lower : 1/2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at *
  linarith

lemma log_n (ℓ : ℕ) : Real.log (S.n ℓ) = (ℓ:ℝ)*Real.log 2 + Real.log S.N := by
  rw [S.n_real,Real.log_mul (by positivity) S.real_pos.ne',Real.log_pow]

lemma q_le (ℓ : ℕ) : S.q ℓ ≤ S.N^2 := by
  have hn : 1 ≤ (S.N:ℝ) := by linarith [S.real_large]
  have h (r : ℝ) (hr : r ≤ 2) : ⌈(S.N:ℝ)^r⌉₊ ≤ S.N^2 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn hr
  match ℓ with
  | 0 | 1 | 2 => rw [q]; exact h _ (by norm_num)
  | _+3 => exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ S.Npos.ne')

private lemma digit_linear (a : ℕ) :
    (S.digits a:ℝ) * Real.log 5 ≤ ((a:ℝ)+5)*S.N := by
  have hL := Real.log_le_self S.real_pos.le
  have h5 := Real.log_le_self (by norm_num : (0:ℝ) ≤ 5)
  exact (S.digit_bounds a).2.le.trans
    (by nlinarith [S.real_large, Nat.cast_nonneg (α := ℝ) a])

private lemma jump_bound (ℓ : ℕ) :
    2*((S.jump ℓ:ℝ)+2)*Real.log 5 ≤ (S.N:ℝ)^9 := by
  have hN := S.real_large
  have hn : 1 ≤ (S.N:ℝ) := by linarith
  have hq : ((S.q ℓ - 1:ℕ):ℝ) ≤ (S.N:ℝ)^2 :=
    by exact_mod_cast (Nat.sub_le _ _).trans (S.q_le ℓ)
  have he : (S.e:ℝ)*Real.log 5 ≤ 25*S.N := by
    unfold e
    convert S.digit_linear 20 using 1
    norm_num
  have hd : (S.d:ℝ)*Real.log 5 ≤ 2005*S.N := by
    unfold d
    convert S.digit_linear 2000 using 1
    norm_num
  have ht := Real.log_le_self (by norm_num : (0:ℝ) ≤ 5)
  have hqe := mul_le_mul hq he
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) (sq_nonneg _)
  have hp : (S.N:ℝ) ≤ (S.N:ℝ)^3 := le_self_pow₀ hn (by decide)
  have hg : (10000:ℝ) ≤ (S.N:ℝ)^6 :=
    (show (10000:ℝ) ≤ 64^6 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN 6)
  have hc := mul_le_mul_of_nonneg_right hg (pow_pos S.real_pos 3).le
  rw [← pow_add,show 6+3=9 from rfl] at hc
  ring_nf at hqe
  unfold jump
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith

lemma step_jump (hJ : (S.N:ℝ)^200 ≤ J) (ℓ : ℕ) :
    step 5 J * ((S.jump ℓ:ℝ)+2) ≤ 1/(S.N:ℝ)^191 := by
  have hp := S.real_pos
  have hj := S.J_pos hJ
  rw [step,Int.cast_ofNat,div_mul_eq_mul_div,div_le_div_iff₀ hj (by positivity),one_mul]
  refine le_trans ?_ hJ
  rw [show (S.N:ℝ)^200 = (S.N:ℝ)^9 * (S.N:ℝ)^191 from pow_add _ 9 191]
  exact mul_le_mul_of_nonneg_right ((mul_right_comm _ _ _).trans_le (S.jump_bound ℓ))
    (by positivity)

lemma step_depth (hJ : (S.N:ℝ)^200 ≤ J) (ℓ : ℕ) :
    step 5 J * ((S.D ℓ:ℝ)+2) ≤ ((ℓ:ℝ)+1)/(S.N:ℝ)^191 := by
  induction ℓ with
  | zero => simpa [D,S.depth_succ,S.depth_zero] using S.step_jump hJ 0
  | succ ℓ ih =>
    have hj := S.step_jump hJ (ℓ+1)
    have hstep := AtomicMellin.step_pos (by decide : (1:ℤ)<5) (S.J_pos hJ)
    have he : S.D (ℓ+1) = S.D ℓ + S.jump (ℓ+1) := rfl
    rw [he,Nat.cast_add,Nat.cast_succ,add_div]
    linarith

lemma step_D_two (hJ : (S.N:ℝ)^200 ≤ J) :
    step 5 J * S.D 2 ≤ 1/(S.N:ℝ)^190 := by
  have hstep := AtomicMellin.step_pos (by decide : (1:ℤ)<5) (S.J_pos hJ)
  have hp := S.real_pos
  refine le_trans (b := step 5 J * ((S.D 2:ℝ)+2)) (by linarith) ((S.step_depth hJ 2).trans ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity),show (S.N:ℝ)^191 = (S.N:ℝ)^190 * S.N from pow_succ _ 190]
  push_cast
  rw [one_mul,mul_comm ((S.N:ℝ)^190)]
  exact mul_le_mul_of_nonneg_right (by linarith [S.real_large]) (pow_pos hp 190).le

lemma rho_loss (hJ : (S.N:ℝ)^200 ≤ J) (ℓ : ℕ) :
    (rho 5 J ^ (S.D ℓ+2))⁻¹ ≤ (S.n ℓ:ℝ)^(1/100:ℝ) := by
  have hn := S.real_large
  have hN : 1 ≤ (S.N:ℝ) := by linarith
  have h2 := log_two_lower
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ S.N)
  have hL : ((ℓ:ℝ)+1)/2 ≤ Real.log (S.n ℓ) := by
    rw [S.log_n]
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hm : (200:ℝ) ≤ (S.N:ℝ)^191 := by
    refine le_trans (b := (S.N:ℝ)^2) (by nlinarith) ?_
    exact pow_le_pow_right₀ hN (by decide)
  have hs : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos _)
  rw [rho,← Real.exp_nat_mul,← Real.exp_neg,Real.rpow_def_of_pos hs,Real.exp_le_exp]
  push_cast
  rw [show -(((S.D ℓ:ℝ)+2)* -step 5 J) = step 5 J*((S.D ℓ:ℝ)+2) by ring]
  refine (S.step_depth hJ ℓ).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<200) hm).trans
    (by linarith)


/-- The first sampling level has unit mass. All later levels use n⁻⁴. -/
def sampleMass : ℕ → ℝ
  | 0 => 1
  | ℓ+1 => 1 / (S.n (ℓ+1):ℝ)^4

lemma sampleMass_bound (ℓ : ℕ) : 0 ≤ S.sampleMass ℓ ∧ S.sampleMass ℓ ≤ 1 := by
  cases ℓ with
  | zero => simp [sampleMass]
  | succ ℓ =>
    rw [sampleMass]
    exact ⟨by positivity,one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (S.n_one _))
      |>.trans_eq (one_div_one)⟩

private lemma sample_majorant (hJ : (S.N:ℝ)^200 ≤ J) (ℓ : ℕ) :
    ((S.n (ℓ+1):ℝ)*2)*(S.sampleMass (ℓ+1) / rho 5 J ^ (S.D (ℓ+1)+2)) ≤
      2 * ((1/4:ℝ)^ℓ) := by
  have hn := S.n_one (ℓ+1)
  have hp : 0 < (S.n (ℓ+1):ℝ) := by linarith
  have hρ : (rho 5 J ^ (S.D (ℓ+1)+2))⁻¹ ≤ (S.n (ℓ+1):ℝ) :=
    (S.rho_loss hJ _).trans
      ((Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ)/100 ≤ 1)).trans_eq
        (Real.rpow_one _))
  have hs : (2:ℝ)^ℓ ≤ (S.n (ℓ+1):ℝ) := by
    rw [S.n_real,pow_succ,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith [S.real_large])
  rw [sampleMass,div_eq_mul_inv (1 / _)]
  calc
    _ ≤ ((S.n (ℓ+1):ℝ)*2)*(1/(S.n (ℓ+1):ℝ)^4 * S.n (ℓ+1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (by positivity))
        (by positivity)
    _ = 2 * (1/(S.n (ℓ+1):ℝ)^2) := by field_simp
    _ ≤ 2 * (1/((2:ℝ)^ℓ)^2) := by gcongr
    _ = _ := by rw [div_pow,one_pow,← pow_mul,Nat.mul_comm,pow_mul]; norm_num

/-- Summability in the exact two-sign index used by the sampling grid. -/
theorem sampleMass_summable (hJ : (S.N:ℝ)^200 ≤ J) :
    Summable (fun i : Node S.n => S.sampleMass i.1 / rho 5 J ^ (S.D i.1+2)) := by
  have hp : 0 < rho 5 J := Real.exp_pos _
  rw [summable_sigma_of_nonneg (fun i => div_nonneg (S.sampleMass_bound i.1).1
    (pow_pos hp _).le)]
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    ZMod.card,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le _ (S.sample_majorant hJ)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left 2)
  exact fun i => mul_nonneg (by positivity)
    (div_nonneg (S.sampleMass_bound _).1 (pow_pos hp _).le)

end SectionFive.Scale

