import CentralBranch
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The compact central profile

We use the analytic inverse D on the support of the cutoff. The
argument of D stays inside a fixed interval, shrinking to zero as σ
grows. The profile agrees with the prescribed radii below the cutoff.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section

namespace AbsoluteMoment.Atomic.Central


/-- Conditions on the local parameters. -/
structure Data (J : ℝ) (p : ℕ) (D : ℝ → ℝ) (R κ T : ℝ) : Prop where
  branch : Branch J p D R
  order : (p:ℝ) = 2 * (J+1)
  pos : 0 < κ
  large : 2 ≤ T
  small : κ * (2*T)^(J+1) < R

/-- The exponent yD(κ y^β), where β = J+1. -/
def exponent (J : ℝ) (D : ℝ → ℝ) (κ y : ℝ) := y * D (κ * y^(J+1))

def profileY (J : ℝ) (D : ℝ → ℝ) (κ T y : ℝ) :=
  Real.smoothTransition (3 - 2*(y/T)) * Real.exp (-exponent J D κ y)

def profile (J : ℝ) (D : ℝ → ℝ) (κ T w : ℝ) := profileY J D κ T (w^2/2)

variable {J R κ T : ℝ} {p : ℕ} {D : ℝ → ℝ}

lemma Data.Tpos (h : Data J p D R κ T) : 0 < T := by linarith [h.large]
lemma Data.dpos (h : Data J p D R κ T) : 0 < J+1 := by linarith [h.branch.Jge]
lemma Data.ppos (h : Data J p D R κ T) : 0 < p := by
  have : (0:ℝ) < p := by linarith [h.order,h.dpos]
  exact_mod_cast this

lemma Data.mem {y : ℝ} (h : Data J p D R κ T) (hy : 0 ≤ y) (hy' : y ≤ 2*T) :
    κ*y^(J+1) ∈ Icc 0 R :=
  ⟨mul_nonneg h.pos.le (Real.rpow_nonneg hy _),
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy hy' h.dpos.le) h.pos.le).trans h.small.le⟩

lemma Data.exponent_mono (h : Data J p D R κ T) :
    StrictMonoOn (exponent J D κ) (Icc 0 (2*T)) := by
  intro x hx y hy hxy
  have X := h.mem hx.1 hx.2
  have Y := h.mem hy.1 hy.2
  have hm := h.branch.mono X Y
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hxy.le h.dpos.le) h.pos.le)
  exact mul_lt_mul_of_pos_of_nonneg' hxy hm (zero_lt_one.trans_le (h.branch.one_le X)) hy.1

lemma Data.exponent_ge (h : Data J p D R κ T) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 2*T) :
    y ≤ exponent J D κ y := le_mul_of_one_le_right hy (h.branch.one_le (h.mem hy hy'))

lemma Data.profileY_zero (h : Data J p D R κ T) {y : ℝ} (hy : 2*T ≤ y) :
    profileY J D κ T y = 0 := by
  have hc : 2 ≤ y/T := (le_div_iff₀ h.Tpos).mpr hy
  rw [profileY, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma Data.profileY_eq (h : Data J p D R κ T) {y : ℝ} (hy : y ≤ T) :
    profileY J D κ T y = Real.exp (-exponent J D κ y) := by
  have hc : y/T ≤ 1 := (div_le_one h.Tpos).mpr hy
  rw [profileY, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma profileY_nonneg (J : ℝ) (D : ℝ → ℝ) (κ T y : ℝ) : 0 ≤ profileY J D κ T y :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_pos _).le

lemma Data.profileY_anti (h : Data J p D R κ T) :
    AntitoneOn (profileY J D κ T) (Ici 0) := by
  intro x hx y hy hxy
  rcases le_total (2*T) y with hy' | hy'
  · rw [h.profileY_zero hy']
    exact profileY_nonneg _ _ _ _ _
  apply mul_le_mul
  · exact Real.smoothTransition.monotone
      (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hxy h.Tpos.le) (by norm_num)) _)
  · exact Real.exp_le_exp.mpr (neg_le_neg
      (h.exponent_mono.monotoneOn ⟨hx,hxy.trans hy'⟩ ⟨hy,hy'⟩ hxy))
  · exact (Real.exp_pos _).le
  · exact Real.smoothTransition.nonneg _

lemma Data.profileY_gaussian (h : Data J p D R κ T) {y : ℝ} (hy : 0 ≤ y) :
    profileY J D κ T y ≤ Real.exp (-y) := by
  rcases le_total (2*T) y with hy' | hy'
  · rw [h.profileY_zero hy']
    exact (Real.exp_pos _).le
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (Real.smoothTransition.le_one _)).trans
    (Real.exp_le_exp.mpr (neg_le_neg (h.exponent_ge hy hy')))

lemma Data.profileY_continuous (h : Data J p D R κ T) {y : ℝ} (hy : 0 ≤ y) :
    ContinuousAt (profileY J D κ T) y := by
  rcases le_or_gt y (2*T) with hy' | hy'
  · have hc : ContinuousAt (fun u => D (κ * u^(J+1))) y :=
      (h.branch.analytic _ (h.mem hy hy')).continuousAt.comp (f := fun u => κ * u^(J+1))
        (continuous_const.mul (Real.continuous_rpow_const h.dpos.le)).continuousAt
    exact (Real.smoothTransition.continuousAt.comp (by fun_prop)).mul
      (ContinuousAt.rexp (continuousAt_id.mul hc).neg)
  · exact (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      ((lt_mem_nhds hy').mono fun _ hx => h.profileY_zero hx.le)

lemma Data.continuous (h : Data J p D R κ T) : Continuous (profile J D κ T) :=
  continuous_iff_continuousAt.mpr fun w =>
    (h.profileY_continuous (show 0 ≤ w^2/2 by positivity)).comp (f := fun w : ℝ => w^2/2)
      (show ContinuousAt (fun w : ℝ => w^2/2) w by fun_prop)

lemma Data.origin (h : Data J p D R κ T) : profile J D κ T 0 = 1 := by
  simp [profile, h.profileY_eq h.Tpos.le, exponent]

lemma profile_even (J : ℝ) (D : ℝ → ℝ) (κ T w : ℝ) :
    profile J D κ T (-w) = profile J D κ T w := by simp [profile]

lemma Data.support (h : Data J p D R κ T) {w : ℝ} (hw : 2*√T ≤ |w|) :
    profile J D κ T w = 0 := by
  apply h.profileY_zero
  nlinarith [pow_le_pow_left₀ (by positivity) hw 2, Real.sq_sqrt h.Tpos.le, sq_abs w]

lemma Data.gaussian (h : Data J p D R κ T) (w : ℝ) :
    profile J D κ T w ≤ Real.exp (-w^2/2) := by
  rw [neg_div]
  exact h.profileY_gaussian (by positivity)

lemma Data.unit (h : Data J p D R κ T) (w : ℝ) : |profile J D κ T w| ≤ 1 := by
  rw [abs_of_nonneg (show 0 ≤ profile J D κ T w from profileY_nonneg _ _ _ _ _)]
  exact (h.gaussian w).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w]))


private lemma Data.inverse (h : Data J p D R κ T) {u : ℝ} (hu : 0 < u) (hu' : u ≤ T) :
    0 < radius J κ u ∧ radius J κ u ^ 2 / 2 ≤ u ∧
      exponent J D κ (radius J κ u ^ 2 / 2) = u := by
  let z := κ * u^(J+1)
  have hz : z ∈ Icc 0 R := h.mem hu.le (by linarith [h.Tpos])
  obtain ⟨hH,hH'⟩ := h.branch.Hbound z hz
  have hp : 0 < H J z := by linarith
  have hp' : 0 < radius J κ u := mul_pos (Real.sqrt_pos.mpr (by positivity)) hp
  have hy : radius J κ u ^ 2 / 2 = u * H J z ^ 2 := by
    rw [radius, mul_pow, Real.sq_sqrt (by positivity)]
    change (2*u) * H J z ^ 2 / 2 = _
    ring
  refine ⟨hp',hy.trans_le (mul_le_of_le_one_right hu.le (pow_le_one₀ hp.le hH')),?_⟩
  have he : (H J z ^ 2)^(J+1) = H J z ^ p := by
    rw [← Real.rpow_natCast_mul hp.le, ← Real.rpow_natCast (H J z) p, h.order,
      Nat.cast_ofNat]
  rw [hy, exponent, Real.mul_rpow hu.le (sq_nonneg _), he, ← mul_assoc κ,
    mul_assoc u, mul_comm (H J z ^ 2), h.branch.inverse z hz, mul_one]

/-- The cutoff does not affect levels at or below T. -/
lemma Data.level (h : Data J p D R κ T) {u : ℝ} (hu : 0 < u) (hu' : u ≤ T) (w : ℝ) :
    Real.exp (-u) < profile J D κ T w ↔ |w| < radius J κ u := by
  obtain ⟨hp,hy,hy'⟩ := h.inverse hu hu'
  have h0 : 0 ≤ radius J κ u ^ 2 / 2 := by positivity
  have hw : 0 ≤ w^2/2 := by positivity
  have hsq : |w| < radius J κ u ↔ w^2/2 < radius J κ u ^ 2/2 := by
    rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2), ← sq_abs w]
    exact (sq_lt_sq₀ (abs_nonneg w) hp.le).symm
  rw [hsq, profile]
  constructor
  · intro ht
    by_contra! hg
    have hlt := h.profileY_anti (show radius J κ u ^ 2 / 2 ∈ Ici 0 from h0)
      (show w^2/2 ∈ Ici 0 from hw) hg
    rw [h.profileY_eq (hy.trans hu'), hy'] at hlt
    exact not_lt.mpr hlt ht
  · intro hx
    rw [h.profileY_eq (hx.le.trans (hy.trans hu')), Real.exp_lt_exp, neg_lt_neg_iff]
    exact (h.exponent_mono ⟨hw,by linarith⟩ ⟨h0,by linarith⟩ hx).trans_eq hy'


/-- The coefficient of |w|^p in the argument of D. -/
def scale (J κ : ℝ) : ℝ := κ / (2:ℝ)^(J+1)

lemma scaled_argument (hp : (p:ℝ) = 2*(J+1)) (κ w : ℝ) :
    κ * (w^2/2)^(J+1) = scale J κ * |w|^p := by
  rw [scale, Real.div_rpow (sq_nonneg _) (by norm_num), ← Real.rpow_natCast |w|, hp,
    Real.rpow_mul (abs_nonneg w), Real.rpow_two, sq_abs]
  ring

private lemma Data.diff (h : Data J p D R κ T) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ T) :
    |profileY J D κ T y - Real.exp (-y)| ≤ y * (D (κ*y^(J+1)) - 1) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (h.profileY_gaussian hy)), h.profileY_eq hy']
  let d := exponent J D κ y - y
  have hd : 0 ≤ d := sub_nonneg.mpr (h.exponent_ge hy (by linarith))
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have h2 : Real.exp (-y) * (-d + 1) ≤ Real.exp (-exponent J D κ y) := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, show -y + -d = -exponent J D κ y by unfold d; ring]
  have h3 : Real.exp (-y) * d ≤ d := mul_le_of_le_one_left hd h1
  rw [show y * (D (κ*y^(J+1)) - 1) = d by unfold d exponent; ring]
  linarith

/-- The analytic perturbation agrees with the Gaussian to order p+2. -/
theorem Data.germ (h : Data J p D R κ T) :
    (fun w => profile J D κ T w - Real.exp (-w^2/2)) =O[𝓝 0]
      (fun w : ℝ => |w|^(p+2)) := by
  obtain ⟨C,hC,hb⟩ := Asymptotics.isBigO_iff'.mp h.branch.tangent.isBigO_sub
  have ha : 0 < scale J κ := div_pos h.pos (by positivity)
  refine Asymptotics.isBigO_iff.mpr ⟨C*scale J κ/2,?_⟩
  have ht : Tendsto (fun w : ℝ => scale J κ * |w|^p) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℝ => scale J κ * |w|^p) := by fun_prop
    simpa [zero_pow h.ppos.ne'] using (hc.tendsto 0)
  have hy : ∀ᶠ w : ℝ in 𝓝 0, w^2/2 ≤ T :=
    (show ContinuousAt (fun w : ℝ => w^2/2) 0 by fun_prop).eventually
      (ge_mem_nhds (by simpa using h.Tpos))
  filter_upwards [ht.eventually hb, hy] with w hw hw'
  simp only [Real.norm_eq_abs, h.branch.origin, sub_zero] at hw
  simp only [Real.norm_eq_abs, profile, neg_div, abs_of_nonneg (pow_nonneg (abs_nonneg w) (p+2))]
  refine (h.diff (by positivity) hw').trans ?_
  rw [scaled_argument h.order]
  calc
    _ ≤ w^2/2 * (C * |scale J κ * |w|^p|) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hw) (by positivity)
    _ = _ := by
      rw [abs_of_nonneg (show 0 ≤ scale J κ * |w|^p by positivity), pow_add, sq_abs]
      ring

end AbsoluteMoment.Atomic.Central
