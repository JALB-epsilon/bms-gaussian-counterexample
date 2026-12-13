import SideBaseline
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Local changes of variable

The adjustment uses a sine series times the inner window. The bound on
its first derivative is uniform in the carrier frequency. Higher derivative
bounds are needed only after choosing that frequency.
-/

namespace AbsoluteMoment.Atomic.Side

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section
open scoped ContDiff

abbrev Seq := ℕ → ℝ
abbrev Ball (s : ℕ) (R : ℝ) := {a : Seq // Size s a R}

def term (A : ℝ) (a : Seq) (k n : ℕ) (t : ℝ) :=
  a n * ((n:ℝ)*A)^k * Real.sin ((n:ℝ)*A*t+(k:ℝ)*(π/2))

def osc (A : ℝ) (a : Seq) (k : ℕ) (t : ℝ) := ∑' n, term A a k n t

def disp (A : ℝ) (a : Seq) (t : ℝ) := A⁻¹ * (inner t * osc A a 0 t)
def speed (A : ℝ) (a : Seq) (t : ℝ) :=
  1 + A⁻¹ * (deriv inner t * osc A a 0 t + inner t * osc A a 1 t)
def motion (A : ℝ) (a : Seq) (t : ℝ) := t + disp A a t

theorem term_deriv (A : ℝ) (a : Seq) (k n : ℕ) (t : ℝ) :
    HasDerivAt (term A a k n) (term A a (k+1) n t) t := by
  have h := ((((hasDerivAt_id' t).const_mul ((n:ℝ)*A)).add_const
    ((k:ℝ)*(π/2))).sin).const_mul (a n * ((n:ℝ)*A)^k)
  unfold term
  rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)*A*t + ((k:ℝ)+1)*(π/2) =
    (n:ℝ)*A*t + (k:ℝ)*(π/2)+π/2 by ring,Real.sin_add_pi_div_two]
  convert h using 1
  ring

variable {A D R : ℝ} {a b : Seq} {s k : ℕ}

theorem term_le (hA : 0 ≤ A) (a : Seq) (hk : k ≤ s) (n : ℕ) (t : ℝ) :
    ‖term A a k n t‖ ≤ A^k * (weight s n * ‖a n‖) := by
  unfold term
  rw [norm_mul, norm_mul,norm_pow,Real.norm_eq_abs (Real.sin _),
    Real.norm_eq_abs ((n:ℝ)*A), abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*A)]
  have h : (n:ℝ)^k ≤ weight s n := by
    unfold weight
    exact (pow_le_pow_left₀ (by positivity) (show (n:ℝ) ≤ 1+n by linarith) k).trans
      (pow_le_pow_right₀ (by simp) hk)
  apply (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
  rw [mul_pow, mul_comm ‖a n‖, mul_comm _ (A^k),mul_assoc]
  gcongr

theorem Size.term_sum (ha : Size s a D) (hA : 0 ≤ A) (hk : k ≤ s) (t : ℝ) :
    HasSum (fun n => term A a k n t) (osc A a k t) :=
  ((ha.summable.mul_left (A^k)).of_norm_bounded (fun n => term_le hA a hk n t)).hasSum

theorem Size.osc_le (ha : Size s a D) (hA : 0 ≤ A) (hk : k ≤ s) (t : ℝ) :
    ‖osc A a k t‖ ≤ A^k * D := by
  apply ((ha.term_sum hA hk t).norm_le_of_bounded (ha.summable.hasSum.mul_left (A^k))
    (fun n => term_le hA a hk n t)).trans
  exact mul_le_mul_of_nonneg_left ha.bound (by positivity)

theorem Size.osc_cont (ha : Size s a D) (hA : 0 ≤ A) (hk : k ≤ s) :
    Continuous (osc A a k) := by
  exact continuous_tsum (fun n => (continuous_iff_continuousAt.mpr
    (fun t => (term_deriv A a k n t).continuousAt)))
    (ha.summable.mul_left (A^k)) (term_le hA a hk)

theorem Size.osc_deriv (ha : Size s a D) (hA : 0 ≤ A) (hk : k+1 ≤ s) (t : ℝ) :
    HasDerivAt (osc A a k) (osc A a (k+1) t) t :=
  hasDerivAt_tsum (ha.summable.mul_left (A^(k+1))) (term_deriv A a k)
    (term_le hA a hk) (ha.term_sum hA ((Nat.le_succ k).trans hk) 0).summable t

theorem osc_jet (s : ℕ) (R : ℝ) (hA : 0 ≤ A) {j : ℕ} (hk : k+j ≤ s) :
    UJet j (fun p : Ball s R => osc A p k) := by
  induction j generalizing k with
  | zero =>
    refine ⟨fun p => (p.property.osc_cont hA hk).continuousOn,
      max 1 (A^k * R), by positivity,?_⟩
    exact fun p t _ => (p.property.osc_le hA hk t).trans (le_max_right _ _)
  | succ j ih =>
    exact ⟨(ih (k:=k) (by omega)).base,_,fun p t _ => p.property.osc_deriv hA
      (k:=k) (by omega) t, ih (k:=k+1) (by omega)⟩

theorem inner_deriv_smooth : ContDiff ℝ ∞ (deriv inner) :=
  ContDiff.deriv' (by simpa using inner_smooth)

theorem motion_deriv (ha : Size s a D) (hA : 0 ≤ A) (hs : 1 ≤ s) (t : ℝ) :
    HasDerivAt (motion A a) (speed A a t) t :=
  (hasDerivAt_id' t).add
    (((inner_smooth.differentiable (by simp) t).hasDerivAt.mul
      (ha.osc_deriv hA (k:=0) hs t)).const_mul _)

theorem speed_cont (ha : Size s a D) (hA : 0 ≤ A) (hs : 1 ≤ s) :
    Continuous (speed A a) := by
  have hi := inner_smooth.continuous
  have hd := inner_deriv_smooth.continuous
  have h0 := ha.osc_cont hA (Nat.zero_le s)
  have h1 := ha.osc_cont hA hs
  unfold speed
  fun_prop

theorem speed_jet (s : ℕ) (R : ℝ) (hA : 0 ≤ A) {j : ℕ} (hj : j+1 ≤ s) :
    UJet j (fun p : Ball s R => speed A p) := by
  have h0 := osc_jet s R hA (k:=0) (j:=j) (by omega)
  have h1 := osc_jet s R hA (k:=1) (j:=j) (by omega)
  exact (UJet.fixed j contDiff_const).add
    ((UJet.fixed j contDiff_const).mul (((UJet.fixed j inner_deriv_smooth).mul h0).add
      ((UJet.fixed j inner_smooth).mul h1)))


theorem fixed_off {t : ℝ} (ht : t ∉ center) : motion A a t = t := by
  simp [motion,disp,inner_zero ht]

theorem deriv_off (ha : ∀ x, HasDerivAt (motion A a) (speed A a x) x)
    {t : ℝ} (ht : t ∉ center) : speed A a t = 1 := by
  have he : motion A a =ᶠ[𝓝 t] id := by
    filter_upwards [center_closed.isOpen_compl.mem_nhds ht] with x hx
    exact fixed_off hx
  exact (ha t).unique ((hasDerivAt_id t).congr_of_eventuallyEq he)

@[simp] theorem motion_left (A : ℝ) (a : Seq) : motion A a (-1) = -1 :=
  fixed_off (fun h => lt_irrefl _ (center_sub h).1)

@[simp] theorem motion_right (A : ℝ) (a : Seq) : motion A a 1 = 1 :=
  fixed_off (fun h => lt_irrefl _ (center_sub h).2)

structure Ready (A : ℝ) (a : Seq) : Prop where
  derivative : ∀ t, HasDerivAt (motion A a) (speed A a t) t
  continuous : Continuous (speed A a)
  lower : ∀ t, 1/2 ≤ speed A a t

def SmallBall (R : ℝ) :=
  ∀ {s : ℕ} {A : ℝ} {a : Seq}, 1 ≤ s → 1 ≤ A → Size s a R → Ready A a

theorem small_ball : ∃ R : ℝ, 0 < R ∧ SmallBall R := by
  obtain ⟨C,hC,bC⟩ := (UJet.fixed (P:=Unit) 0 inner_smooth).base.bound
  obtain ⟨D,hD,bD⟩ := (UJet.fixed (P:=Unit) 0 inner_deriv_smooth).base.bound
  let R := 1/(2*(C+D))
  have hR : 0 < R := by unfold R;positivity
  refine ⟨R,hR,?_⟩
  intro s A a hs hA ha
  have h0 : 0 < A := zero_lt_one.trans_le hA
  have hd := motion_deriv ha h0.le hs
  refine ⟨hd, speed_cont ha h0.le hs,?_⟩
  intro t
  by_cases ht : t ∈ center
  · have ht' := small_band (Ioo_subset_Icc_self (center_sub ht))
    have h1 : ‖osc A a 0 t‖ ≤ R := by
      simpa using ha.osc_le h0.le (Nat.zero_le s) t
    have h2 : ‖osc A a 1 t‖ ≤ A*R := by
      simpa using ha.osc_le h0.le hs t
    have h3 : ‖deriv inner t * osc A a 0 t + inner t * osc A a 1 t‖ ≤ A/2 := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      apply (add_le_add (mul_le_mul (bD () t ht') h1 (norm_nonneg _) hD.le)
        (mul_le_mul (bC () t ht') h2 (norm_nonneg _) hC.le)).trans
      have eq : D*(A*R)+C*(A*R) = A/2 := by
        unfold R
        field_simp
        ring
      rw [← eq]
      gcongr
      exact le_mul_of_one_le_left hR.le hA
    rw [Real.norm_eq_abs] at h3
    rw [speed, inv_mul_eq_div]
    have he := (le_div_iff₀ h0).mpr
      (show (-1/2:ℝ)*A ≤ deriv inner t * osc A a 0 t + inner t * osc A a 1 t by
        linarith [(abs_le.mp h3).1])
    linarith
  · rw [deriv_off hd ht]
    norm_num

theorem Ready.cont (ha : Ready A a) : Continuous (motion A a) :=
  continuous_iff_continuousAt.mpr (fun t => (ha.derivative t).continuousAt)

theorem Ready.mono (ha : Ready A a) : StrictMono (motion A a) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(ha.derivative t).deriv]
  exact lt_of_lt_of_le (by norm_num) (ha.lower t)

theorem Ready.maps (ha : Ready A a) :
    MapsTo (motion A a) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
  intro t ht
  exact ⟨by simpa using ha.mono.monotone ht.1,by simpa using ha.mono.monotone ht.2⟩

theorem Ready.surj (ha : Ready A a) : Function.Surjective (motion A a) := by
  intro x
  by_cases h : x ∈ center
  · have hx : x ∈ Icc (motion A a (-1)) (motion A a 1) := by
      simpa using (Ioo_subset_Icc_self (center_sub h))
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1)
      ha.cont.continuousOn hx
    exact ⟨t,ht⟩
  · exact ⟨x,fixed_off h⟩

def profile (A : ℝ) (a : Seq) (w : ℝ) :=
  carrier A (Function.invFun (motion A a) w)

theorem Ready.param (ha : Ready A a) (t : ℝ) :
    profile A a (motion A a t) = carrier A t := by
  rw [profile,Function.leftInverse_invFun ha.mono.injective t]

theorem Ready.prof_cont (ha : Ready A a) : Continuous (profile A a) := by
  let e := ha.mono.orderIsoOfSurjective _ ha.surj
  have he : profile A a = carrier A ∘ e.symm := by
    funext w
    obtain ⟨t,rfl⟩ := ha.surj w
    rw [ha.param]
    change carrier A t = carrier A (e.symm (e t))
    rw [e.symm_apply_apply]
  rw [he]
  exact (carrier_cont _).comp e.symm.continuous

theorem Ready.support (ha : Ready A a) (t : ℝ) (ht : 1 < |t|) : profile A a t = 0 := by
  have hn : t ∉ shell := by
    intro h
    exact not_le_of_gt ht (abs_le.mpr (Ioo_subset_Icc_self (shell_sub h)))
  have h := ha.param t
  rw [fixed_off (mt (@center_sub_shell t) hn),carrier,outer_zero hn, Complex.ofReal_zero,
    zero_mul] at h
  exact h

theorem profile_le (A : ℝ) (a : Seq) (t : ℝ) : ‖profile A a t‖ ≤ 1 := carrier_le _ _

@[simp] theorem profile_zero (A : ℝ) : profile A 0 = carrier A := by
  have hm : motion A 0 = id := by
    funext t
    simp [motion,disp,osc,term]
  funext t
  rw [profile,hm]
  exact congrArg (carrier A) (Function.leftInverse_invFun Function.injective_id t)


theorem Ready.change (ha : Ready A a) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc (-1:ℝ) 1)) :
    (∫ w in (-1:ℝ)..1, g w) =
    ∫ t in (-1:ℝ)..1, (speed A a t:ℂ) * g (motion A a t) := by
  have h := intervalIntegral.integral_comp_smul_deriv' (a := -1) (b := 1)
    (fun t _ => ha.derivative t) ha.continuous.continuousOn
    (hg.mono (by rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)];exact ha.maps.image_subset))
  rw [motion_left,motion_right] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t _
  exact Complex.real_smul

theorem Ready.phase (ha : Ready A a) (w : ℝ) :
    Test shell (fun t => Complex.I * (speed A a t:ℂ)) w
      (fun t => Atomic.phase w (motion A a t)) := by
  let F' (t : ℝ) := (w:ℂ) * (Complex.I * (speed A a t:ℂ)) * Atomic.phase w (motion A a t)
  have hf : Continuous F' :=
    (continuous_const.mul (continuous_const.mul
      (Complex.continuous_ofReal.comp ha.continuous))).mul
      ((phase_continuous w).comp ha.cont)
  refine ⟨by simp,F',?_,hf.intervalIntegrable _ _,fun _ _ => rfl⟩
  intro t _
  have h := (phase_deriv w (motion A a t)).scomp t (ha.derivative t)
  erw [Complex.real_smul] at h
  unfold F'
  convert h using 1
  ring

theorem Ready.inverse (ha : Ready A a) (y : ℝ) :
    inverseRow (profile A a) y =
    ((1 / (2*π) : ℝ) : ℂ) * ∫ t in (-1:ℝ)..1,
      Atomic.phase (-y) (motion A a t) * (carrier A t * (speed A a t:ℂ)) := by
  unfold inverseRow
  congr 1
  let g (w : ℝ) := Atomic.phase (-y) w * profile A a w
  calc
    _ = ∫ w, g w := by
      congr 1
      funext w
      have h : Atomic.phase (-w) y = Atomic.phase (-y) w := by
        unfold Atomic.phase
        congr 1
        push_cast
        ring
      rw [h]
    _ = ∫ w in (-1:ℝ)..1, g w := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro w hw
      have h : 1 < |w| := lt_of_not_ge (fun h => hw (abs_le.mp h))
      unfold g
      rw [ha.support _ h,mul_zero]
    _ = _ := by
      rw [ha.change (g:=g) ((phase_continuous (-y)).mul ha.prof_cont).continuousOn]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [g,ha.param]
      ring

theorem profile_decay {B : ℕ} (hR : SmallBall R) (hA : 1 ≤ A) (hs : B+1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Seq, Size s a R → ∀ y,
      ‖inverseRow (profile A a) y‖ ≤ C / (1+|y|)^B := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hready (p : Ball s R) : Ready A p := hR (by omega) hA p.property
  have hc : ContDiff ℝ ∞ (carrier A) := by
    have hh : ContDiff ℝ ∞ (fun t:ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
    have hg : ContDiff ℝ ∞ (fun t => (outer t:ℂ)) := hh.comp outer_smooth
    unfold carrier phase
    fun_prop
  have hj := (speed_jet s R ha.le hs).cast
  have hv : Vanishes shell (fun p : Ball s R => fun t => carrier A t * (speed A p t:ℂ)) := by
    intro p t _ hn
    simp [carrier,outer_zero hn]
  have hl : ∀ p : Ball s R, ∀ t ∈ band, 1/2 ≤ ‖Complex.I * (speed A p t:ℂ)‖ := by
    intro p t _
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact ((hready p).lower t).trans (le_abs_self _)
  obtain ⟨C,hC,bC⟩ := uniform_test_decay shell_closed shell_sub ((UJet.fixed B hc).mul hj)
    hv ((UJet.fixed B contDiff_const).mul hj) (by norm_num : (0:ℝ)<1/2) hl
  refine ⟨1/(2*π)*C,by positivity,?_⟩
  intro a h y
  have hr := hready ⟨a,h⟩
  have hb := bC ⟨a,h⟩ (-y) _ (hr.phase (-y))
  rw [abs_neg] at hb
  rw [hr.inverse,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ)<1/(2*π)),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

#print axioms small_ball
#print axioms profile_decay

end
end AbsoluteMoment.Atomic.Side

