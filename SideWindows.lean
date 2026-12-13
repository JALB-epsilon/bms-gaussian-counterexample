import SideJet
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth windows for the correction

The wider window cuts off a rotating phase. The narrower window localizes
the changes of variable to the region where the wider window equals one.
Its Fourier coefficients vanish at every nonzero multiple of four.
-/

namespace AbsoluteMoment.Atomic.Side

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section
open scoped ContDiff

theorem summable_reserve : Summable (fun n : ℕ => 1 / weight 2 n) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    (show Function.Injective (fun n : ℕ => n+1) by intro a b h; exact Nat.add_right_cancel h)
  simpa [Function.comp_def, weight, add_comm] using h

theorem summable_modes : Summable (fun k : ℤ => 1 / weight 2 k.natAbs) := by
  apply Summable.of_nat_of_neg <;> simpa using summable_reserve

theorem fourier_wave (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2:ℝ)) = wave n x := by
  rw [fourier_coe_apply]
  unfold wave phase
  congr 1
  push_cast
  ring

theorem smooth_budget (s : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {D : Set ℝ} (hD : IsClosed D) (hs : D ⊆ Ioo (-1:ℝ) 1)
    (hv : ∀ t, t ∉ D → f t = 0) :
    ∃ C : ℝ, 0 < C ∧ Budget s f C := by
  letI : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩
  have hp : f (-1) = f (-1+2) := by
    rw [show (-1:ℝ)+2=1 by norm_num, hv _ (fun h => lt_irrefl _ (hs h).1),
      hv _ (fun h => lt_irrefl _ (hs h).2)]
  let F : C(AddCircle (2:ℝ),ℂ) :=
    ⟨AddCircle.liftIco 2 (-1) f, AddCircle.liftIco_continuous hp hf.continuous.continuousOn⟩
  have he (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : F x = f x := by
    change AddCircle.liftIco (2:ℝ) (-1) f x = _
    rcases hx.2.eq_or_lt with h|h
    · have eq1 : ((1:ℝ):AddCircle (2:ℝ)) = ((-1:ℝ):AddCircle (2:ℝ)) := by
        simpa only [show (-1:ℝ)+2=1 by norm_num] using (AddCircle.coe_add_period (2:ℝ) (-1))
      rw [h, eq1, show f 1 = f (-1) by simpa only [show (-1:ℝ)+2=1 by norm_num] using hp.symm]
      exact AddCircle.liftIco_coe_apply (show (-1:ℝ) ∈ Ico (-1) (-1+2) by constructor <;> linarith)
    · exact AddCircle.liftIco_coe_apply ⟨hx.1, by linarith⟩
  have he' (k : ℤ) : fourierCoeff F k = (1/2:ℂ) * coefficient f (-k) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ (-1), show (-1:ℝ)+2=1 by norm_num]
    erw [Complex.real_smul]
    push_cast
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    dsimp only
    erw [he _ ht, fourier_wave, smul_eq_mul]
  obtain ⟨M,hM,bM⟩ := uniform_phase_decay hD hs
    (UJet.fixed (P := Unit) (s+2) hf) (fun _ t _ hn => hv t hn)
  have summ : Summable (modeCost s id (fourierCoeff F)) := by
    refine Summable.of_nonneg_of_le (cost_nn _ _ _) ?_ (summable_modes.mul_left M)
    intro k
    have hk : weight (s+2) k.natAbs ≤ (1 + |π * (-k:ℤ)|)^(s+2) := by
      unfold weight
      rw [abs_mul, abs_of_pos Real.pi_pos, Int.cast_neg, abs_neg, Nat.cast_natAbs, Int.cast_abs]
      gcongr
      exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
    have hb : ‖fourierCoeff F k‖ ≤ M / weight (s+2) k.natAbs := by
      rw [he', norm_mul]
      calc
        _ ≤ ‖coefficient f (-k)‖ := by
          apply mul_le_of_le_one_left (norm_nonneg _)
          norm_num
        _ ≤ _ := (bM () _).trans
          (div_le_div_of_nonneg_left hM.le (weight_pos _ _) hk)
    change weight s k.natAbs * ‖fourierCoeff F k‖ ≤ _
    have h2 := weight_pos 2 k.natAbs
    have hh := weight_pos s k.natAbs
    calc
      _ ≤ weight s k.natAbs * (M / weight (s+2) k.natAbs) :=
        mul_le_mul_of_nonneg_left hb hh.le
      _ = _ := by
        rw [show weight (s+2) k.natAbs = weight s k.natAbs * weight 2 k.natAbs
          by simp only [weight,pow_add]]
        field_simp
  have hsum : Summable (fourierCoeff F) :=
    summ.of_norm_bounded (cost_dom s id (fourierCoeff F))
  refine ⟨max 1 (∑' k, modeCost s id (fourierCoeff F) k), by positivity,
    ⟨⟨ℤ,inferInstance,id,fourierCoeff F,summ,le_max_right _ _,?_⟩⟩⟩
  intro x hx
  have h := has_pointwise_sum_fourier_series_of_summable hsum (x:AddCircle (2:ℝ))
  simpa only [he _ hx, fourier_wave, smul_eq_mul, id] using h


def step (t : ℝ) := Real.smoothTransition (8*t + 1/2)
def outer (t : ℝ) := step (t + 3/4) - step (t - 3/4)
def inner (t : ℝ) := step (t + 1/4) - step (t - 1/4)
def center := Icc (-3/8:ℝ) (3/8)
def shell := Icc (-7/8:ℝ) (7/8)

theorem center_closed : IsClosed center := isClosed_Icc
theorem shell_closed : IsClosed shell := isClosed_Icc
theorem center_sub_shell : center ⊆ shell :=
  Icc_subset_Icc (by norm_num) (by norm_num)
theorem shell_sub : shell ⊆ Ioo (-1:ℝ) 1 :=
  Icc_subset_Ioo (by norm_num) (by norm_num)
theorem center_sub : center ⊆ Ioo (-1:ℝ) 1 := center_sub_shell.trans shell_sub

theorem step_smooth : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (f := fun t : ℝ => 8*t+1/2) (by fun_prop)

theorem step_zero {x : ℝ} (h : x ≤ -1/16) : step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_one {x : ℝ} (h : 1/16 ≤ x) : step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem outer_smooth : ContDiff ℝ ∞ outer :=
  (step_smooth.comp (f := fun t : ℝ => t + 3/4) (by fun_prop)).sub
    (step_smooth.comp (f := fun t : ℝ => t - 3/4) (by fun_prop))

theorem inner_smooth : ContDiff ℝ ∞ inner :=
  (step_smooth.comp (f := fun t : ℝ => t + 1/4) (by fun_prop)).sub
    (step_smooth.comp (f := fun t : ℝ => t - 1/4) (by fun_prop))

theorem outer_range (t : ℝ) : outer t ∈ Icc (0:ℝ) 1 := by
  unfold outer
  rcases le_total t 0 with h | h
  · rw [step_zero (x := t-3/4) (by linarith),sub_zero]
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · rw [step_one (x := t+3/4) (by linarith)]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem outer_one {t : ℝ} (ht : t ∈ center) : outer t = 1 := by
  obtain ⟨h,h'⟩ := ht
  unfold outer
  rw [step_one (x := t+3/4) (by linarith), step_zero (by linarith), sub_zero]

theorem outer_zero {t : ℝ} (ht : t ∉ shell) : outer t = 0 := by
  simp only [shell, mem_Icc, not_and_or, not_le] at ht
  unfold outer
  rcases ht with h|h
  · rw [step_zero (by linarith), step_zero (by linarith), sub_self]
  · rw [step_one (by linarith), step_one (by linarith), sub_self]

theorem inner_zero {t : ℝ} (ht : t ∉ center) : inner t = 0 := by
  simp only [center, mem_Icc, not_and_or, not_le] at ht
  unfold inner
  rcases ht with h|h
  · rw [step_zero (by linarith), step_zero (by linarith), sub_self]
  · rw [step_one (by linarith), step_one (by linarith), sub_self]

theorem inner_budget (s : ℕ) : ∃ H : ℝ, 0 < H ∧ Budget s (fun t => (inner t:ℂ)) H := by
  exact smooth_budget s (Complex.ofRealCLM.contDiff.comp inner_smooth)
    center_closed center_sub (by intro t ht; simp [inner_zero ht])

theorem time_budget (s : ℕ) : ∃ T : ℝ, 0 < T ∧ Budget s (fun t => ((t * outer t : ℝ):ℂ)) T :=
  smooth_budget s (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul outer_smooth))
    shell_closed shell_sub (by intro t ht; simp [outer_zero ht])


theorem wave_shift (k : ℤ) (x : ℝ) : wave (4*k) (x + 1/2) = wave (4*k) x := by
  unfold wave phase
  push_cast
  rw [show (π:ℂ) * (4 * k) * ((x:ℂ) + 1/2) * Complex.I =
    (π:ℂ) * (4*k) * x * Complex.I + k * (2 * (π:ℂ) * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem half_integral (k : ℤ) :
    (∫ x in (1/2:ℝ)..1, wave (4*k) x) = if k = 0 then 1/2 else 0 := by
  split_ifs with hk
  · subst k
    simp [intervalIntegral.integral_const]
    norm_num
    erw [Complex.real_smul]
    norm_num
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=1/2) (b:=1)
    (fun x _ => wave_deriv (4*k) x)
    ((continuous_const.mul (continuous_wave (4*k))).intervalIntegrable _ _)
  have h' := wave_shift k (1/2)
  rw [show (1/2:ℝ)+1/2=1 by norm_num] at h'
  rw [h',sub_self] at h
  erw [intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    push_cast
    exact mul_ne_zero (mul_ne_zero hπ (mul_ne_zero (by norm_num) hk')) Complex.I_ne_zero)

theorem inner_moment (k : ℤ) :
    coefficient (fun t => (inner t:ℂ)) (4*k) = if k = 0 then 1/2 else 0 := by
  let F (x : ℝ) := wave (4*k) x * (step (x + 1/4):ℂ)
  have hu : Continuous F :=
    (continuous_wave _).mul (Complex.continuous_ofReal.comp
      (step_smooth.continuous.comp (continuous_id.add continuous_const)))
  have hs (x : ℝ) : wave (4*k) (x + -1/2) = wave (4*k) x := by
    simpa only [show x + -1/2 + 1/2=x by ring] using (wave_shift k (x + -1/2)).symm
  have he (x : ℝ) : wave (4*k) x * (inner x:ℂ) = F x - F (x + -1/2) := by
    simp only [F, hs, inner, show x + -1/2 + 1/4=x-1/4 by ring, Complex.ofReal_sub, mul_sub]
  have hL : (∫ x in (-1+-1/2:ℝ)..-1, F x) = 0 := by
    calc
      _ = ∫ _ in (-1+-1/2:ℝ)..-1, (0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (-1+-1/2:ℝ) ≤ -1)] at hx
        simp only [F, step_zero (x:=x+1/4) (by linarith [hx.2]), Complex.ofReal_zero,mul_zero]
      _ = _ := by simp
  have hR : (∫ x in (1+-1/2:ℝ)..1, F x) = if k = 0 then 1/2 else 0 := by
    rw [show (1+-1/2:ℝ)=1/2 by norm_num, ← half_integral]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hx
    simp only [F, step_one (x:=x+1/4) (by linarith [hx.1]), Complex.ofReal_one,mul_one]
  unfold coefficient
  simp only [he]
  have hu' : Continuous (fun x => F (x + -1/2)) :=
    hu.comp (continuous_id.add continuous_const)
  erw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hu'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable (-1) (1+-1/2)) (hu.intervalIntegrable _ 1) (μ:=volume)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable (-1+-1/2) (-1)) (hu.intervalIntegrable _ (1+-1/2)) (μ:=volume)
  rw [← h1, ← h2,hL,hR]
  abel

#print axioms smooth_budget
#print axioms inner_moment

end
end AbsoluteMoment.Atomic.Side

