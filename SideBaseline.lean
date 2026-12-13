import SideWindows

/-!
# The residual before the coefficient adjustment

On the part of the window above half height, the normalized logarithmic
derivative of the rotating wave stays away from zero. Repeated integration
by parts gives arbitrary polynomial decay. On the rest of the window,
one integration by parts suffices because high powers decay geometrically.
-/

namespace AbsoluteMoment.Atomic.Side

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section
open scoped ContDiff

abbrev Tilt := {u : ℝ // |u| ≤ 1/4}
abbrev Rate := {A : ℝ // 1 ≤ A}

def radial (u t : ℝ) : ℂ := (((1 + u*t)^2 : ℝ):ℂ)⁻¹
def localMoment (G : ℝ → ℂ) (u : ℝ) (n : ℕ) :=
  ∫ t in (-1:ℝ)..1, G t ^ n / (((1 + u*t)^2 : ℝ):ℂ)
def carrier (A t : ℝ) : ℂ := (outer t:ℂ) * phase A t
def cutoff (t : ℝ) := Real.smoothTransition (4 * outer t - 2)
def upper := {t : ℝ | 1/2 ≤ outer t}
def padded (t : ℝ) := outer t + 1 - Real.smoothTransition (4 * outer t - 1)
def logRate (A t : ℝ) : ℂ := Complex.I + ((A⁻¹ * (deriv outer t * (padded t)⁻¹) : ℝ):ℂ)

theorem radial_pos (u : Tilt) {t : ℝ} (ht : t ∈ band) : 1/2 ≤ 1 + (u:ℝ)*t := by
  have ha : |t| ≤ 2 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have hb : |(u:ℝ)*t| ≤ 1/4 * 2 := by
    rw [abs_mul]
    exact mul_le_mul u.property ha (abs_nonneg _) (by norm_num)
  linarith [(abs_le.mp hb).1]

theorem radial_jet {P : Type} (u : P → Tilt) (k : ℕ) :
    UJet k (fun p t => radial (u p) t) := by
  have hf : UJet k (fun p t => 1 + (u p:ℝ)*t) :=
    (UJet.fixed k contDiff_const).add
      ((UJet.const k ⟨1/4, fun p => by simpa using (u p).property⟩).mul
        (UJet.fixed k contDiff_id))
  have hi := hf.inv (c:=1/2) (by norm_num)
    (fun p t ht => (radial_pos (u p) ht).trans (le_abs_self _))
  simpa only [radial, sq, mul_inv,Complex.ofReal_mul,Complex.ofReal_inv] using (hi.mul hi).cast

theorem radial_cont (u : Tilt) : ContinuousOn (radial u) band :=
  (radial_jet (fun _ : Unit => u) 0).base.cont ()

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul outer_smooth).sub contDiff_const)

theorem padded_smooth : ContDiff ℝ ∞ padded :=
  (outer_smooth.add contDiff_const).sub
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul outer_smooth).sub contDiff_const))

theorem padded_pos (t : ℝ) : 1/4 ≤ padded t := by
  unfold padded
  by_cases ht : outer t ≤ 1/4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    linarith [(outer_range t).1]
  · linarith [Real.smoothTransition.le_one (4 * outer t - 1)]

theorem padded_eq {t : ℝ} (ht : t ∈ upper) : padded t = outer t := by
  change 1/2 ≤ outer t at ht
  unfold padded
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem upper_closed : IsClosed upper :=
  isClosed_le continuous_const outer_smooth.continuous

theorem upper_sub : upper ⊆ Ioo (-1:ℝ) 1 := by
  intro t ht
  apply shell_sub
  change 1/2 ≤ outer t at ht
  by_contra h
  rw [outer_zero h] at ht
  norm_num at ht

theorem logRate_lower (A t : ℝ) : 1 ≤ ‖logRate A t‖ := by
  simpa only [logRate,Complex.add_im,Complex.I_im,Complex.ofReal_im,add_zero,abs_one]
    using Complex.abs_im_le_norm (logRate A t)

theorem logRate_jet {P : Type} (A : P → Rate) (k : ℕ) :
    UJet k (fun p t => logRate (A p) t) := by
  have hd : ContDiff ℝ ∞ (deriv outer) := ContDiff.deriv' (by simpa using outer_smooth)
  have hi : UJet k (fun _ : P => fun t => (padded t)⁻¹) := by
    apply (UJet.fixed k padded_smooth).inv (c:=1/4) (by norm_num)
    exact fun _ t _ => (padded_pos t).trans (le_abs_self _)
  have hc : UJet k (fun p _ => (A p:ℝ)⁻¹) := by
    refine UJet.const k ⟨1, fun p => ?_⟩
    have h := (A p).property
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ h
  exact (UJet.fixed k contDiff_const).add (hc.mul ((UJet.fixed k hd).mul hi)).cast

theorem carrier_cont (A : ℝ) : Continuous (carrier A) :=
  (Complex.continuous_ofReal.comp outer_smooth.continuous).mul (phase_continuous A)

theorem carrier_le (A t : ℝ) : ‖carrier A t‖ ≤ 1 := by
  rw [carrier,norm_mul,phase_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (outer_range t).1]
  exact (outer_range t).2

theorem carrier_pow (A t : ℝ) (n : ℕ) :
    carrier A t ^ n = ((outer t ^ n : ℝ):ℂ) * phase (n*A) t := by
  rw [carrier,mul_pow,phase,phase,← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring


theorem outer_deriv (t : ℝ) : HasDerivAt outer (deriv outer t) t :=
  (outer_smooth.differentiable (by simp) t).hasDerivAt

theorem outer_deriv_smooth : ContDiff ℝ ∞ (deriv outer) :=
  ContDiff.deriv' (by simpa using outer_smooth)

theorem carrier_test (A : Rate) (n : ℕ) (hn : 0 < n) :
    Test upper (logRate A) ((n:ℝ)*A) (fun t => carrier A t ^ n) := by
  have hA : (0:ℝ) < A := lt_of_lt_of_le zero_lt_one A.property
  let F' (t : ℝ) :=
    (((n:ℝ)*outer t^(n-1)*deriv outer t : ℝ):ℂ)*phase (n*A) t +
      ((outer t^n : ℝ):ℂ)*((((n:ℝ)*A:ℝ):ℂ)*Complex.I*phase (n*A) t)
  have hc : Continuous F' := by
    have hg := outer_smooth.continuous
    have hd := outer_deriv_smooth.continuous
    have hp := phase_continuous ((n:ℝ)*A)
    unfold F'
    fun_prop
  refine ⟨fun t _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (carrier_le _ _),
    F', ?_,hc.intervalIntegrable _ _, ?_⟩
  · intro t _
    simp only [carrier_pow]
    exact ((outer_deriv t).fun_pow n).ofReal_comp.mul (phase_deriv _ _)
  · intro t ht
    have hot : outer t ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le ht)
    have hpow : outer t ^ n = outer t ^ (n-1)*outer t := by
      rw [← pow_succ,Nat.sub_add_cancel hn]
    have h0 : (A.val:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    have h1 : (outer t:ℂ) ≠ 0 := by exact_mod_cast hot
    simp only [F',logRate,padded_eq ht, carrier_pow, hpow]
    push_cast
    field_simp
    ring

theorem upper_estimate (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (A : Rate) (u : Tilt) (n : ℕ),
    0 < n →
    ‖∫ t in (-1:ℝ)..1, carrier A t ^ n * ((cutoff t:ℂ) * radial u t)‖ ≤
      C / (1 + |(n:ℝ)*A|)^k := by
  have hj : UJet k (fun p : Rate × Tilt => fun t => (cutoff t:ℂ) * radial p.2 t) :=
    (UJet.fixed k cutoff_smooth).cast.mul (radial_jet Prod.snd k)
  have hv : Vanishes upper (fun p : Rate × Tilt => fun t => (cutoff t:ℂ) * radial p.2 t) := by
    intro p t _ hn
    change ¬ 1/2 ≤ outer t at hn
    dsimp only
    rw [cutoff,Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero,zero_mul]
  obtain ⟨C,hC,bC⟩ := uniform_test_decay upper_closed upper_sub hj hv
    (logRate_jet Prod.fst k) zero_lt_one (fun _ _ _ => logRate_lower _ _)
  exact ⟨C,hC,fun A u n hn => bC (A,u) _ _ (carrier_test A n hn)⟩

def lowerCut (t : ℝ) := 1 - cutoff t

theorem lowerCut_smooth : ContDiff ℝ ∞ lowerCut := contDiff_const.sub cutoff_smooth

theorem lowerCut_zero {t : ℝ} (ht : 3/4 < outer t) :
    lowerCut t = 0 ∧ deriv lowerCut t = 0 := by
  have he : lowerCut =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [outer_smooth.continuous.continuousAt.eventually (lt_mem_nhds ht)]
      with x hx
    change 3/4 < outer x at hx
    rw [lowerCut,cutoff,Real.smoothTransition.one_of_one_le (by linarith),sub_self]
  exact ⟨he.eq_of_nhds,by rw [he.deriv_eq];simp⟩

theorem power_geometric_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n:ℝ)^k * (3/4)^n ≤ C := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k (r := (3/4:ℝ)) (by norm_num)
  exact ⟨max 1 (∑' n : ℕ, (n:ℝ)^k * (3/4)^n), by positivity,
    fun n => (h.le_tsum n (by intro j _; positivity)).trans (le_max_right _ _)⟩


def lowAmp (k n : ℕ) (t : ℝ) : ℝ := lowerCut t * ((n:ℝ)^k * outer t ^ n)

def lowDer (k n : ℕ) (t : ℝ) : ℝ :=
  deriv lowerCut t * ((n:ℝ)^k * outer t^n) +
  lowerCut t * ((n:ℝ)^k * ((n:ℝ) * outer t^(n-1) * deriv outer t))

theorem lowAmp_deriv (k n : ℕ) (t : ℝ) :
    HasDerivAt (lowAmp k n) (lowDer k n t) t :=
  (lowerCut_smooth.differentiable (by simp) t).hasDerivAt.mul
    (((outer_deriv t).fun_pow n).const_mul _)

theorem low_jet (k : ℕ) : UJet 1 (lowAmp k) := by
  obtain ⟨M,hM,bM⟩ := power_geometric_bound k
  obtain ⟨N,hN,bN⟩ := power_geometric_bound (k+1)
  have hu (n : ℕ) (t : ℝ) (ht : outer t ≤ 3/4) :
      ‖(n:ℝ)^k * outer t ^ n‖ ≤ M := by
    rw [norm_mul,norm_pow,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (outer_range t).1,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (outer_range t).1 ht _)
      (by positivity)).trans (bM n)
  have hv (n : ℕ) (t : ℝ) (ht : outer t ≤ 3/4) :
      ‖(n:ℝ)^(k+1) * outer t ^ (n-1)‖ ≤ N * (4/3) := by
    rw [norm_mul,norm_pow,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (outer_range t).1,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (n:ℝ)^(k+1) * (3/4)^(n-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (outer_range t).1 ht _) (by positivity)
      _ ≤ _ := by
        cases n with
        | zero => simp; positivity
        | succ n =>
          have h := bN (n+1)
          rw [pow_succ (3/4:ℝ)] at h
          simp only [Nat.add_sub_cancel]
          linarith
  have hd : ContDiff ℝ ∞ (deriv lowerCut) :=
    ContDiff.deriv' (by simpa using lowerCut_smooth)
  obtain ⟨C,hC,bC⟩ := (UJet.fixed (P:=Unit) 0 lowerCut_smooth).base.bound
  obtain ⟨D,hD,bD⟩ := (UJet.fixed (P:=Unit) 0 hd).base.bound
  obtain ⟨E,hE,bE⟩ := (UJet.fixed (P:=Unit) 0 outer_deriv_smooth).base.bound
  refine ⟨⟨fun n => (continuous_iff_continuousAt.mpr
    (fun t => (lowAmp_deriv k n t).continuousAt)).continuousOn, C*M, by positivity, ?_⟩,
    lowDer k, fun n t _ => lowAmp_deriv k n t, ⟨?_, D*M+C*(N*(4/3)*E),by positivity,?_⟩⟩
  · intro n t ht
    rcases le_or_gt (outer t) (3/4) with ht'|ht'
    · rw [lowAmp,norm_mul]
      exact mul_le_mul (bC () t ht) (hu n t ht') (norm_nonneg _) hC.le
    · rw [lowAmp,(lowerCut_zero ht').1,zero_mul,norm_zero]
      positivity
  · intro n
    have h1 := hd.continuous
    have h2 := lowerCut_smooth.continuous
    have h3 := outer_smooth.continuous
    have h4 := outer_deriv_smooth.continuous
    unfold lowDer
    fun_prop
  · intro n t ht
    rcases le_or_gt (outer t) (3/4) with ht'|ht'
    · rw [lowDer,show (n:ℝ)^k * ((n:ℝ) * outer t^(n-1) * deriv outer t) =
        (n:ℝ)^(k+1) * outer t^(n-1) * deriv outer t by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul (lowerCut t), norm_mul _ (deriv outer t)]
      exact add_le_add (mul_le_mul (bD () t ht) (hu n t ht') (norm_nonneg _) hD.le)
        (mul_le_mul (bC () t ht)
          (mul_le_mul (hv n t ht') (bE () t ht) (norm_nonneg _) (by positivity))
          (by positivity) hC.le)
    · simp only [lowDer,(lowerCut_zero ht').1,(lowerCut_zero ht').2,zero_mul,add_zero,norm_zero]
      positivity


theorem UJet.reindex {P Q E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → ℝ → E} {k : ℕ} (hf : UJet k f) (a : Q → P) :
    UJet k (fun q => f (a q)) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C,hC,bC⟩ := hf.base.bound
    exact ⟨fun q => hf.base.cont (a q), C,hC,fun q => bC (a q)⟩
  | succ k ih =>
    obtain ⟨df,df',jf⟩ := hf.2
    exact ⟨(ih hf.lower).base,_,fun q => df' (a q), ih jf⟩

theorem low_estimate (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (u : Tilt) (n : ℕ) (w : ℝ),
    0 < n →
    ‖∫ t in (-1:ℝ)..1, phase w t * ((lowAmp k n t:ℂ) * radial u t)‖ ≤ C / (1 + |w|) := by
  let P := {n : ℕ // 0 < n} × Tilt
  have hj : UJet 1 (fun p : P => fun t => (lowAmp k p.1 t:ℂ) * radial p.2 t) :=
    ((low_jet k).reindex (fun p : P => p.1.val)).cast.mul (radial_jet Prod.snd 1)
  have hv : Vanishes shell (fun p : P => fun t => (lowAmp k p.1 t:ℂ) * radial p.2 t) := by
    intro p t _ hn
    simp only [lowAmp,outer_zero hn,zero_pow p.1.property.ne',mul_zero,Complex.ofReal_zero,zero_mul]
  obtain ⟨C,hC,bC⟩ := uniform_phase_decay shell_closed shell_sub hj hv
  exact ⟨C,hC,fun u n w hn => by simpa using bC (⟨n,hn⟩,u) w⟩


def highPart (A u : ℝ) (n : ℕ) (t : ℝ) :=
  carrier A t ^ n * ((cutoff t:ℂ) * radial u t)
def lowPart (A u : ℝ) (n : ℕ) (t : ℝ) :=
  carrier A t ^ n * ((lowerCut t:ℂ) * radial u t)

theorem split_baseline (A : ℝ) (u : Tilt) (n : ℕ) :
    localMoment (carrier A) u n =
      (∫ t in (-1:ℝ)..1, highPart A u n t) + ∫ t in (-1:ℝ)..1, lowPart A u n t := by
  have hh : ContinuousOn (highPart A u n) band :=
    ((carrier_cont A).pow n).continuousOn.mul
      ((Complex.continuous_ofReal.comp cutoff_smooth.continuous).continuousOn.mul (radial_cont u))
  have hl : ContinuousOn (lowPart A u n) band :=
    ((carrier_cont A).pow n).continuousOn.mul
      ((Complex.continuous_ofReal.comp lowerCut_smooth.continuous).continuousOn.mul (radial_cont u))
  erw [← intervalIntegral.integral_add (hh.mono uSmall_band).intervalIntegrable
    (hl.mono uSmall_band).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [highPart,lowPart,lowerCut,radial,Complex.ofReal_sub,Complex.ofReal_one,div_eq_mul_inv]
  ring

theorem lowPart_scaling (k n : ℕ) (A u : ℝ) :
    (n:ℝ)^k * ‖∫ t in (-1:ℝ)..1, lowPart A u n t‖ =
      ‖∫ t in (-1:ℝ)..1, phase (n*A) t * ((lowAmp k n t:ℂ) * radial u t)‖ := by
  have hh : (n:ℝ)^k = ‖((n:ℂ)^k)‖ := by simp
  rw [hh, ← norm_mul]
  erw [← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [lowPart,carrier_pow,lowAmp]
  push_cast
  ring

theorem baseline_estimate (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A u : ℝ) (n : ℕ), 1 ≤ A → |u| ≤ 1/4 → 0 < n →
      ‖localMoment (carrier A) u n‖ ≤ C / (A * weight k n) := by
  obtain ⟨M,hM,bM⟩ := upper_estimate k
  obtain ⟨N,hN,bN⟩ := low_estimate k
  refine ⟨2^k*(M+N), by positivity,?_⟩
  intro A u n hA hu hn
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hprod : A * (n:ℝ)^k ≤ (1 + |(n:ℝ)*A|)^k := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*A)]
    calc
      _ ≤ A^k * (n:ℝ)^k := by
        gcongr
        exact le_self_pow₀ hA (by omega)
      _ ≤ _ := by rw [← mul_pow,mul_comm A];gcongr;linarith
  have hprod' : A ≤ 1 + |(n:ℝ)*A| := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*A)]
    nlinarith
  have hβ : A * (n:ℝ)^k * ‖localMoment (carrier A) u n‖ ≤ M + N := by
    rw [split_baseline A ⟨u,hu⟩ n]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ A*(n:ℝ)^k)).trans
    rw [mul_add]
    apply add_le_add
    · apply (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp (bM ⟨A,hA⟩ ⟨u,hu⟩ n hn)
    · rw [mul_assoc,lowPart_scaling]
      apply (mul_le_mul_of_nonneg_right hprod' (norm_nonneg _)).trans
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp (bN ⟨u,hu⟩ n _ hn)
  rw [le_div_iff₀ (mul_pos ha (weight_pos _ _)),mul_comm]
  calc
    _ ≤ A * (2*(n:ℝ))^k * ‖localMoment (carrier A) u n‖ := by
      unfold weight
      gcongr
      linarith
    _ = 2^k * (A * (n:ℝ)^k * ‖localMoment (carrier A) u n‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hβ (by positivity)

#print axioms baseline_estimate

end
end AbsoluteMoment.Atomic.Side

