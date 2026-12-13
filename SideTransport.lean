import SideDisplacement

/-!
# The exact moment difference

An explicit primitive of the rational weight turns the variation of the
side moments into a diagonal term and one sampled coefficient. No expansion
of the phase is used.
-/

namespace AbsoluteMoment.Atomic.Side

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section

def primitive (A : ℝ) (a : Seq) (u t : ℝ) :=
  motion A a t / (1 + u * motion A a t)

def jac (A : ℝ) (a : Seq) (u t : ℝ) :=
  speed A a t / (1 + u * motion A a t)^2

variable {K s n : ℕ} {A R : ℝ} {a b : Seq}

theorem Ready.nz (ha : Ready A a) (u : Tilt) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    1 + (u:ℝ)*motion A a t ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by norm_num) (radial_pos u (small_band (ha.maps ht))))

theorem Ready.primitive_cont (ha : Ready A a) (u : Tilt) :
    ContinuousOn (primitive A a u) (Icc (-1:ℝ) 1) :=
  ha.cont.continuousOn.div
    (continuous_const.add (continuous_const.mul ha.cont)).continuousOn (fun _ ht => ha.nz u ht)

theorem Ready.jac_cont (ha : Ready A a) (u : Tilt) :
    ContinuousOn (jac A a u) (Icc (-1:ℝ) 1) :=
  ha.continuous.continuousOn.div
    ((continuous_const.add (continuous_const.mul ha.cont)).pow 2).continuousOn
    (fun _ ht => pow_ne_zero _ (ha.nz u ht))

theorem Ready.primitive_deriv (ha : Ready A a) (u : Tilt) (t : ℝ)
    (ht : t ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (primitive A a u) (jac A a u t) t := by
  have hd := ha.derivative t
  have h := hd.fun_div ((hd.const_mul u.val).const_add 1) (ha.nz u ht)
  unfold primitive jac
  convert h using 1
  ring

theorem Ready.local_change (ha : Ready A a) (u : Tilt) (n : ℕ) :
    localMoment (profile A a) u n =
      ∫ t in (-1:ℝ)..1, carrier A t ^ n * (jac A a u t:ℂ) := by
  have hc : ContinuousOn (fun w => profile A a w ^ n / (((1+u.val*w)^2:ℝ):ℂ))
      (Icc (-1:ℝ) 1) := by
    simp only [div_eq_mul_inv]
    exact (ha.prof_cont.pow n).continuousOn.mul ((radial_cont u).mono small_band)
  rw [localMoment,ha.change hc]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [ha.param,jac,Complex.ofReal_div]
  ring

def jacDiff (A : ℝ) (a b : Seq) (u t : ℝ) : ℂ := (jac A a u t:ℂ) - (jac A b u t:ℂ)
def primDiff (A : ℝ) (a b : Seq) (u t : ℝ) : ℂ :=
  (primitive A a u t:ℂ) - (primitive A b u t:ℂ)

theorem Ready.jac_integral (ha : Ready A a) (hb : Ready A b) (u : Tilt) (n : ℕ) :
    localMoment (profile A a) u n - localMoment (profile A b) u n =
      ∫ t in (-1:ℝ)..1, Atomic.phase (n*A) t * jacDiff A a b u t := by
  have hi (d : Seq) (hd : Ready A d) : IntervalIntegrable
      (fun t => carrier A t ^ n * (jac A d u t:ℂ)) volume (-1:ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact ((carrier_cont A).pow n).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (hd.jac_cont u))
  rw [ha.local_change u n,hb.local_change u n, ← intervalIntegral.integral_sub
    (hi a ha) (hi b hb)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ center
  · simp only [carrier_pow,outer_one ht,one_pow,Complex.ofReal_one,one_mul,jacDiff,mul_sub]
  · simp only [jacDiff,jac,deriv_off ha.derivative ht,deriv_off hb.derivative ht,
      fixed_off ht,sub_self,mul_zero]


theorem Ready.local_ibp (ha : Ready A a) (hb : Ready A b) (u : Tilt) (n : ℕ) :
    localMoment (profile A a) u n - localMoment (profile A b) u n =
      -(((n*A:ℝ):ℂ) * Complex.I) *
        ∫ t in (-1:ℝ)..1, Atomic.phase (n*A) t * primDiff A a b u t := by
  have hi : IntervalIntegrable (jacDiff A a b u) volume (-1:ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact (Complex.continuous_ofReal.comp_continuousOn (ha.jac_cont u)).sub
      (Complex.continuous_ofReal.comp_continuousOn (hb.jac_cont u))
  have hh (t : ℝ) (ht : t ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt (primDiff A a b u) (jacDiff A a b u t) t := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    exact (ha.primitive_deriv u t ht).ofReal_comp.sub (hb.primitive_deriv u t ht).ofReal_comp
  rw [ha.jac_integral hb u n]
  erw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => phase_deriv ((n:ℝ)*A) t) hh
    ((continuous_const.mul (phase_continuous _)).intervalIntegrable _ _) hi]
  have he : primDiff A a b u 1 = 0 := by simp [primDiff,primitive]
  have he' : primDiff A a b u (-1) = 0 := by simp [primDiff,primitive]
  rw [he,he',mul_zero,mul_zero,sub_zero,zero_sub,neg_mul]
  erw [← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_assoc _ _ _

theorem Ready.primitive_split (ha : Ready A a) (hb : Ready A b)
    (sa : Size s a R) (sb : Size s b R) (hA : 0 ≤ A) (u : Tilt)
    (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    primDiff A a b u t = (disp A (a-b) t:ℂ) + distortion A a b u t := by
  have hn : ((1+u.val*motion A a t:ℝ):ℂ) ≠ 0 := by exact_mod_cast ha.nz u ht
  have hm : ((1+u.val*motion A b t:ℝ):ℂ) ≠ 0 := by exact_mod_cast hb.nz u ht
  simp only [primDiff,primitive,distortion,stretch,←sa.motion_sub sb hA,
    Complex.ofReal_sub,Complex.ofReal_div]
  field_simp
  push_cast
  ring

theorem Ready.split_coeff (ha : Ready A a) (hb : Ready A b)
    (sa : Size s a R) (sb : Size s b R) (hA : 0 ≤ A) (u : Tilt)
    (k : ℤ) :
    coefficient (primDiff A a b u) k =
      coefficient (fun t => (disp A (a-b) t:ℂ)) k +
      coefficient (distortion A a b u) k := by
  have hc : ContinuousOn (primDiff A a b u) (Icc (-1:ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (ha.primitive_cont u)).sub
      (Complex.continuous_ofReal.comp_continuousOn (hb.primitive_cont u))
  have hd : Continuous (fun t => (disp A (a-b) t:ℂ)) := by
    simp only [←sa.motion_sub sb hA]
    exact Complex.continuous_ofReal.comp (ha.cont.sub hb.cont)
  have he : ContinuousOn (distortion A a b u) (Icc (-1:ℝ) 1) := by
    apply (hc.sub hd.continuousOn).congr
    intro t ht
    dsimp only
    rw [ha.primitive_split hb sa sb hA u t ht,add_sub_cancel_left]
  have hp : IntervalIntegrable
      (fun t => wave k t * (disp A (a-b) t:ℂ)) volume (-1:ℝ) 1 :=
    ((continuous_wave k).mul hd).intervalIntegrable _ _
  have hq : IntervalIntegrable
      (fun t => wave k t * distortion A a b u t) volume (-1:ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact (continuous_wave k).continuousOn.mul he
  unfold coefficient
  erw [← intervalIntegral.integral_add hp hq]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
  simp only [ha.primitive_split hb sa sb hA u t ht, mul_add]

theorem local_difference (hK : 0 < K) (ha : Ready (rate K) a) (hb : Ready (rate K) b)
    (sa : Size s a R) (sb : Size s b R)
    {u : ℝ} (hu : |u| ≤ 1/4) (hn : 0 < n) :
    localMoment (profile (rate K) a) u n - localMoment (profile (rate K) b) u n =
      (n:ℂ) * ((((a n-b n:ℝ):ℂ)/4) - (rate K:ℂ) * Complex.I * defect K a b u n) := by
  have hA := (rate_pos hK).le
  have h0 : (rate K:ℂ) ≠ 0 := by exact_mod_cast (rate_pos hK).ne'
  have he : (∫ t in (-1:ℝ)..1, Atomic.phase (n*rate K) t *
      primDiff (rate K) a b u t) =
      coefficient (primDiff (rate K) a b u) (freq K n) := by
    simp only [coefficient,freq_phase]
  rw [ha.local_ibp hb ⟨u,hu⟩ n,he,ha.split_coeff hb sa sb hA ⟨u,hu⟩,
    (sa.sub sb).disp_linear hK hn]
  simp only [defect,Pi.sub_apply,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

#print axioms local_difference

end
end AbsoluteMoment.Atomic.Side

