import SideMotion

/-!
# The sampled displacement and its weighted estimate

At time n the oscillatory integral selects the Fourier mode -4Kn. The
inner window annihilates every nonzero difference of selected frequencies.
-/

namespace AbsoluteMoment.Atomic.Side

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section

def freq (K n : ℕ) : ℤ := 4 * ((K:ℤ)*n)
def rate (K : ℕ) : ℝ := π * (4*(K:ℝ))

variable {K s n : ℕ} {R H D A T σ : ℝ} {a b : Seq}

theorem rate_ge_one (hK : 0 < K) : 1 ≤ rate K := by
  have h : (1:ℝ) ≤ K := by exact_mod_cast hK
  unfold rate
  nlinarith [Real.pi_gt_three]

theorem rate_pos (hK : 0 < K) : 0 < rate K := zero_lt_one.trans_le (rate_ge_one hK)

theorem freq_nat (K n : ℕ) : (freq K n).natAbs = (4*K)*n := by
  rw [show freq K n = ((4*K*n:ℕ):ℤ) by unfold freq;push_cast; ring1]
  exact Int.natAbs_natCast _

theorem freq_large (hK : 0 < K) (n : ℕ) : n ≤ (freq K n).natAbs := by
  rw [freq_nat]
  exact Nat.le_mul_of_pos_left n (by positivity)

theorem freq_inj (hK : 0 < K) : Function.Injective (freq K) := by
  intro n m h
  apply_fun Int.natAbs at h
  rw [freq_nat,freq_nat] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

theorem freq_phase (K n : ℕ) (t : ℝ) :
    wave (freq K n) t = phase (n*rate K) t := by
  unfold wave freq rate
  push_cast
  congr 1
  ring1

theorem term_wave (K : ℕ) (a : Seq) (n : ℕ) (t : ℝ) :
    (term (rate K) a 0 n t:ℂ) =
    ((a n:ℂ)*Complex.I/2) * (wave (-freq K n) t - wave (freq K n) t) := by
  have h : wave (-freq K n) t = phase (-(n*rate K)) t := by
    unfold wave freq rate
    push_cast
    congr 1
    ring1
  rw [h,freq_phase,term,pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero,
    Complex.ofReal_mul,Complex.ofReal_sin,Complex.sin]
  unfold phase
  push_cast
  simp only [neg_mul]
  ring1

theorem Budget.term (s K : ℕ) (a : Seq) (n : ℕ) :
    Budget s (fun t => (Side.term (rate K) a 0 n t:ℂ))
      (weight s (4*K) * (weight s n * ‖a n‖)) := by
  have hu (m : ℤ) : Budget s (wave m) (weight s m.natAbs) := by
    simpa using Budget.single s m 1
  have hb := ((hu (-freq K n)).sub (hu (freq K n))).scale ((a n:ℂ)*Complex.I/2)
  refine (hb.mono ?_).congr (fun t _ => (term_wave K a n t).symm)
  rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
    Int.natAbs_neg,freq_nat]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  calc
    _ = weight s (4*K*n)*‖a n‖ := by ring1
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (weight_mul _ _ _) (norm_nonneg _)

theorem Size.osc_budget (ha : Size s a D) (hK : 0 < K) :
    Budget s (fun t => (osc (rate K) a 0 t:ℂ)) (weight s (4*K) * D) := by
  apply Budget.series (Budget.term s K a) (ha.summable.mul_left _)
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ha.bound (weight_pos _ _).le
  · intro t _
    exact Complex.hasSum_ofReal.mpr (ha.term_sum (rate_pos hK).le (Nat.zero_le s) t)

def motionCost (s K : ℕ) (H : ℝ) := (rate K)⁻¹ * (H * weight s (4*K))

theorem motionCost_pos (hK : 0 < K) (hH : 0 < H) : 0 < motionCost s K H :=
  mul_pos (inv_pos.mpr (rate_pos hK)) (mul_pos hH (weight_pos _ _))

theorem Size.disp_budget (ha : Size s a D) (hK : 0 < K)
    (hh : Budget s (fun t => (inner t:ℂ)) H) :
    Budget s (fun t => (disp (rate K) a t:ℂ)) (motionCost s K H * D) := by
  have hb := (hh.mul (ha.osc_budget hK)).scale (((rate K)⁻¹:ℝ):ℂ)
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (rate_pos hK)),
    disp,Complex.ofReal_mul,motionCost,mul_assoc] using hb

theorem Size.disp_sub (ha : Size s a R) (hb : Size s b R)
    (hA : 0 ≤ A) (t : ℝ) :
    disp A (a-b) t = disp A a t - disp A b t := by
  have h := (ha.term_sum hA (Nat.zero_le s) t).sub (hb.term_sum hA (Nat.zero_le s) t)
  have he : osc A (a-b) 0 t = osc A a 0 t - osc A b 0 t := by
    apply HasSum.tsum_eq
    apply h.congr_fun
    intro i
    simp only [term,Pi.sub_apply,sub_mul]
  simp only [disp,he,mul_sub]

theorem Size.motion_sub (ha : Size s a R) (hb : Size s b R)
    (hA : 0 ≤ A) (t : ℝ) :
    motion A a t - motion A b t = disp A (a-b) t := by
  rw [motion,motion,ha.disp_sub hb hA,add_sub_add_left_eq_sub]


theorem coefficient_sub_scale (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (k : ℤ) (c : ℂ) :
    coefficient (fun t => c * (f t - g t)) k =
      c * (coefficient f k - coefficient g k) := by
  unfold coefficient
  erw [← intervalIntegral.integral_sub
      (((continuous_wave k).mul hf).intervalIntegrable _ _)
      (((continuous_wave k).mul hg).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Pi.mul_apply]
  ring1

theorem coefficient_term (hK : 0 < K) (hn : 0 < n) (a : Seq) (m : ℕ) :
    coefficient (fun t => (inner t:ℂ) * (term (rate K) a 0 m t:ℂ)) (freq K n) =
      if m = n then (a n:ℂ)*Complex.I/4 else 0 := by
  let v (k : ℤ) (t : ℝ) := wave k t * (inner t:ℂ)
  have hv (k : ℤ) : Continuous (v k) :=
    (continuous_wave _).mul (Complex.continuous_ofReal.comp inner_smooth.continuous)
  have he : (fun t => (inner t:ℂ) * (term (rate K) a 0 m t:ℂ)) =
      (fun t => ((a m:ℂ)*Complex.I/2) * (v (-freq K m) t - v (freq K m) t)) := by
    funext t
    rw [term_wave]
    unfold v
    ring1
  have hshift (k : ℤ) : coefficient (v k) (freq K n) =
      coefficient (fun t => (inner t:ℂ)) (freq K n+k) := by
    unfold coefficient
    apply intervalIntegral.integral_congr
    intro t _
    simp only [v,wave_add,mul_assoc]
  rw [he,coefficient_sub_scale _ _ (hv _) (hv _),hshift,hshift,
    show freq K n + -freq K m = 4*((K:ℤ)*(n-m:ℤ)) by unfold freq;ring1,
    show freq K n + freq K m = 4*((K:ℤ)*(n+m:ℤ)) by unfold freq;ring1,
    inner_moment, inner_moment]
  have h0 : (K:ℤ) ≠ 0 := by exact_mod_cast hK.ne'
  have h1 : (K:ℤ)*(n+m:ℤ) ≠ 0 := by positivity
  rw [if_neg h1]
  by_cases h : m = n
  · subst m
    simp only [sub_self,mul_zero,if_true]
    ring1
  · rw [if_neg h,if_neg (mul_ne_zero h0 (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)))]
    ring1

theorem Size.coefficient_inner (ha : Size s a D) (hK : 0 < K) (hn : 0 < n) :
    coefficient (fun t => (inner t:ℂ) * (osc (rate K) a 0 t:ℂ)) (freq K n) =
      (a n:ℂ)*Complex.I/4 := by
  let F (m : ℕ) (t : ℝ) :=
    wave (freq K n) t * ((inner t:ℂ) * (term (rate K) a 0 m t:ℂ))
  let μ := volume.restrict (Ioc (-1:ℝ) 1)
  have hc (m : ℕ) : Continuous (F m) :=
    (continuous_wave _).mul ((Complex.continuous_ofReal.comp inner_smooth.continuous).mul
      (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr
        (fun t => (term_deriv _ _ _ _ t).continuousAt))))
  have hi (m : ℕ) : Integrable (F m) μ :=
    (hc m).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨H,hH,hb⟩ := inner_budget s
  have hs : Summable (fun m => ∫ t, ‖F m t‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg (fun _ => norm_nonneg _))
      ?_ (ha.summable.mul_left (2*H))
    intro m
    dsimp only [μ]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    have hg : ∀ t ∈ uIoc (-1:ℝ) 1, ‖‖F m t‖‖ ≤ H * (weight s m * ‖a m‖) := by
      intro t ht
      rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
      simp only [norm_norm,F,norm_mul,norm_wave,one_mul]
      apply mul_le_mul (hb.norm t (Ioc_subset_Icc_self ht)) _ (norm_nonneg _) hH.le
      simpa using term_le (rate_pos hK).le a (Nat.zero_le s) m t
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const hg).trans
    change H * (weight s m * ‖a m‖) * |(1:ℝ) - -1| ≤ 2 * H * (weight s m * ‖a m‖)
    rw [show |(1:ℝ) - -1| = 2 by norm_num,mul_comm _ 2,mul_assoc]
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have he : (∫ t, ∑' m, F m t ∂μ) =
      coefficient (fun t => (inner t:ℂ) * (osc (rate K) a 0 t:ℂ)) (freq K n) := by
    unfold coefficient
    rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    exact (((Complex.hasSum_ofReal.mpr (ha.term_sum (rate_pos hK).le
      (Nat.zero_le s) t)).mul_left (inner t:ℂ)).mul_left (wave (freq K n) t)).tsum_eq
  have hh : ∀ m : ℕ, (∫ t, F m t ∂μ) = if m=n then (a n:ℂ)*Complex.I/4 else 0 := by
    intro m
    unfold μ
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact coefficient_term hK hn a m
  rw [he] at h
  simpa only [hh,tsum_ite_eq] using h.tsum_eq.symm


theorem Size.disp_linear (ha : Size s a D) (hK : 0 < K) (hn : 0 < n) :
    coefficient (fun t => (disp (rate K) a t:ℂ)) (freq K n) =
      (((rate K)⁻¹:ℝ):ℂ) * ((a n:ℂ)*Complex.I/4) := by
  rw [← ha.coefficient_inner hK hn]
  unfold coefficient
  erw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [disp,Complex.ofReal_mul]
  ring1

def stretch (u w : ℝ) : ℂ := ((1+u*w:ℝ):ℂ)⁻¹
def distortion (A : ℝ) (a b : Seq) (u t : ℝ) :=
  (disp A (a-b) t:ℂ) * (stretch u (motion A a t) * stretch u (motion A b t) - 1)

def periodicMotion (A : ℝ) (a : Seq) (t : ℝ) : ℂ :=
  ((t * outer t:ℝ):ℂ) + (disp A a t:ℂ)

theorem Size.periodic_budget (ha : Size s a R) (hK : 0 < K)
    (hh : Budget s (fun t => (inner t:ℂ)) H)
    (ht : Budget s (fun t => ((t * outer t : ℝ):ℂ)) T)
    {u : ℝ} (hu : |u| ≤ 1/σ) :
    Budget s (fun t => (u:ℂ) * periodicMotion (rate K) a t)
      (1/σ * (T + motionCost s K H * R)) := by
  have hb := ht.add (ha.disp_budget hK hh)
  apply (hb.scale (u:ℂ)).mono
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hu hb.nonneg

theorem distortion_periodic (A : ℝ) (a b : Seq) (u t : ℝ) :
    (disp A (a-b) t:ℂ) * ((1+(u:ℂ)*periodicMotion A a t)⁻¹ *
      (1+(u:ℂ)*periodicMotion A b t)⁻¹ - 1) = distortion A a b u t := by
  by_cases h : t ∈ center
  · simp only [periodicMotion,motion,distortion,stretch,outer_one h,mul_one,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]
  · simp [disp,distortion,inner_zero h]

def defect (K : ℕ) (a b : Seq) (u : ℝ) (n : ℕ) :=
  coefficient (distortion (rate K) a b u) (freq K n)

theorem defect_size (ha : Size s a R) (hb : Size s b R)
    (hd : Size s (a-b) D) (hK : 0 < K)
    (hh : Budget s (fun t => (inner t:ℂ)) H)
    (ht : Budget s (fun t => ((t * outer t : ℝ):ℂ)) T)
    {u : ℝ} (hu : |u| ≤ 1/σ) (hs : 1/σ * (T + motionCost s K H * R) ≤ 1/2) :
    Size s (defect K a b u)
      (2 * (motionCost s K H * D * (6 * (1/σ * (T + motionCost s K H * R))))) := by
  have hi := (ha.periodic_budget hK hh ht hu).inverse_pair
    (hb.periodic_budget hK hh ht hu) hs
  have hj := (hd.disp_budget hK hh).mul hi
  exact (hj.congr (fun t _ => distortion_periodic _ _ _ _ t)).extract_size
    (freq K) (freq_inj hK) (freq_large hK)

#print axioms Size.disp_linear
#print axioms defect_size

end
end AbsoluteMoment.Atomic.Side

