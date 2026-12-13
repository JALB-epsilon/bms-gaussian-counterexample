import RescaleIntervals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Superlevel identities for a central interval

A layer at height exp(-u) has radius V(u). Integrating in u gives
the profile's nth power. Integrating the nested strips in the spatial
variable first gives the difference of the reciprocals of the radii.
The sign of each strip and the power estimates at the origin justify
both Fubini interchanges.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section

namespace AbsoluteMoment.Atomic.Central

/-- Superlevel radii for a profile dominated by the Gaussian. -/
structure Layers (Φ V : ℝ → ℝ) : Prop where
  continuous : Continuous Φ
  nonneg : ∀ w, 0 ≤ Φ w
  gaussian : ∀ w, Φ w ≤ Real.exp (-w^2/2)
  pos : ∀ u, 0 < u → 0 < V u
  bound : ∀ u, 0 < u → V u ≤ √(2*u)
  level : ∀ u, 0 < u → ∀ w, Real.exp (-u) < Φ w ↔ |w| < V u

variable {Φ V : ℝ → ℝ} {n : ℕ}

lemma Layers.unit (h : Layers Φ V) (w : ℝ) : Φ w ≤ 1 :=
  (h.gaussian w).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w]))

private def layer (n : ℕ) (x u : ℝ) :=
  if Real.exp (-u) < x then (n:ℝ)*Real.exp (-(n:ℝ)*u) else 0

private lemma layer_nonneg (n : ℕ) (x u : ℝ) : 0 ≤ layer n x u := by
  unfold layer
  split_ifs <;> positivity

private lemma layer_mono (n : ℕ) (u : ℝ) : Monotone (fun x => layer n x u) := by
  intro x y h
  change layer n x u ≤ layer n y u
  unfold layer
  by_cases hx : Real.exp (-u) < x
  · simp [hx, hx.trans_le h]
  · rw [if_neg hx]
    exact layer_nonneg _ _ _

private lemma layer_measurable {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => layer n (f p.1) p.2) := by
  unfold layer
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · fun_prop
  · exact measurable_const

private lemma layer_scalar (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    IntegrableOn (layer n x) (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), layer n x u) = x ^ n := by
  rcases hx.eq_or_lt with rfl | hx
  · have hz : layer n 0 = fun _ => 0 := by
      funext u
      rw [layer, if_neg (not_lt.mpr (Real.exp_pos _).le)]
    simp [hz, zero_pow hn.ne']
  have h0 := Real.log_nonpos hx.le hx'
  have hne : -(n:ℝ) < 0 := neg_neg_of_pos (by positivity)
  have he : layer n x = (Ioi (-Real.log x)).indicator
      (fun u => (n:ℝ)*Real.exp (-(n:ℝ)*u)) := by
    funext u
    simp only [layer, indicator_apply, mem_Ioi, ← Real.lt_log_iff_exp_lt hx, neg_lt]
  rw [he]
  constructor
  · exact (((integrableOn_exp_mul_Ioi hne 0).const_mul (n:ℝ)).indicator measurableSet_Ioi)
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
    max_eq_right (by linarith), integral_const_mul, integral_exp_mul_Ioi hne,
    neg_mul_neg, Real.exp_nat_mul, Real.exp_log hx]
  field_simp

private lemma exchange (F : ℝ → ℝ → ℝ) (g h : ℝ → ℝ)
    (hm : Measurable (Function.uncurry F)) (hp : ∀ x u, 0 ≤ F x u)
    (hi : ∀ x, IntegrableOn (F x) (Ioi (0:ℝ))) (hg : Integrable g)
    (hrow : ∀ x, (∫ u in Ioi (0:ℝ), F x u) = g x)
    (hcol : ∀ u, 0 < u → (∫ x, F x u) = h u) :
    IntegrableOn h (Ioi 0) ∧ (∫ x, g x) = ∫ u in Ioi (0:ℝ), h u := by
  have hpr : Integrable (Function.uncurry F)
      (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hi, ?_⟩
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hp _ _), hrow]
    exact hg
  have hcol' : (fun u => ∫ x, F x u) =ᵐ[volume.restrict (Ioi (0:ℝ))] h :=
    (ae_restrict_mem measurableSet_Ioi).mono hcol
  refine ⟨hpr.integral_prod_right.congr hcol', ?_⟩
  simp_rw [← hrow]
  rw [integral_integral_swap hpr, integral_congr_ae hcol']

private lemma strip_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ w, ((Ico a b).indicator (fun x : ℝ => (x^2)⁻¹)) w) = 1/a - 1/b := by
  have h0 : ∀ x ∈ uIcc a b, x ≠ 0 := by
    rw [uIcc_of_le hab]
    exact fun x hx => (ha.trans_le hx.1).ne'
  have hi : IntervalIntegrable (fun x : ℝ => (x^2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (h0 x hx))
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x : ℝ => -x⁻¹) ((x^2)⁻¹) x := by
    intro x hx
    simpa using (hasDerivAt_inv (h0 x hx)).neg
  rw [integral_indicator measurableSet_Ico, ← integral_Icc_eq_integral_Ico,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring


lemma gaussian_lt {w u : ℝ} :
    Real.exp (-u) < Real.exp (-w^2/2) ↔ |w| < √(2*u) := by
  rw [Real.exp_lt_exp, Real.lt_sqrt (abs_nonneg w), sq_abs]
  constructor <;> intro h <;> linarith

private lemma layer_weighted_col (h : Layers Φ V) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    (∫ w, (layer n (Real.exp (-w^2/2)) u - layer n (Φ w) u) / w^2) =
      2*(n:ℝ)*Real.exp (-(n:ℝ)*u) * (1 / V u - 1 / √(2*u)) := by
  have hV := h.pos u hu
  have hG := h.bound u hu
  let F := (Ico (V u) √(2*u)).indicator (fun x : ℝ => (x^2)⁻¹)
  have hi : Integrable F := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ico
    refine IntegrableOn.mono_set ?_ Ico_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    exact (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hV.trans_le hx.1).ne')
  have e : ∀ w : ℝ, (layer n (Real.exp (-w^2/2)) u - layer n (Φ w) u) / w^2 =
      (n:ℝ)*Real.exp (-(n:ℝ)*u) * (F w + F (-w)) := by
    intro w
    have e' : F w + F (-w) = F |w| := by
      rcases le_total 0 w with hw | hw
      · have hn : -w ∉ Ico (V u) √(2*u) := fun hh => by linarith [hh.1]
        simp only [F, indicator_of_notMem hn, add_zero, abs_of_nonneg hw]
      · have hp : w ∉ Ico (V u) √(2*u) := fun hh => by linarith [hh.1]
        simp only [F, indicator_of_notMem hp, zero_add, abs_of_nonpos hw]
    rw [e']
    simp only [layer, gaussian_lt, h.level u hu, F, indicator_apply, mem_Ico, sq_abs]
    split_ifs <;> first | ring1 | exfalso; grind
  simp_rw [e]
  rw [integral_const_mul, integral_add hi hi.comp_neg, integral_neg_eq_self,
    show (∫ w, F w) = 1/V u - 1/√(2*u) from strip_integral hV hG]
  ring

private lemma layer_col (h : Layers Φ V) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    (∫ w, layer n (Φ w) u) = 2*(n:ℝ)*Real.exp (-(n:ℝ)*u)*V u := by
  have e : (fun w => layer n (Φ w) u) =
      (Ioo (-V u) (V u)).indicator (fun _ => (n:ℝ)*Real.exp (-(n:ℝ)*u)) := by
    funext w
    simp only [layer, h.level u hu, indicator_apply, mem_Ioo, abs_lt]
  rw [e, integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo, max_eq_left (by linarith [h.pos u hu]), smul_eq_mul]
  ring

lemma Layers.power_integrable (h : Layers Φ V) (hn : 0 < n) :
    Integrable (fun w => Φ w ^ n) := by
  refine (integrable_exp_neg_mul_sq (b := (n:ℝ)/2) (by positivity)).mono'
    (h.continuous.pow _).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (h.nonneg w) n)]
  refine (pow_le_pow_left₀ (h.nonneg w) (h.gaussian w) n).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring


/-- The ordinary superlevel identity. -/
theorem Layers.power (h : Layers Φ V) (hn : 0 < n) :
    IntegrableOn (fun u => 2*(n:ℝ)*Real.exp (-(n:ℝ)*u)*V u) (Ioi 0) ∧
      (∫ w, Φ w ^ n) = ∫ u in Ioi (0:ℝ), 2*(n:ℝ)*Real.exp (-(n:ℝ)*u)*V u := by
  refine exchange (fun w u => layer n (Φ w) u) _ _ (layer_measurable h.continuous n)
    (fun _ _ => layer_nonneg _ _ _)
    (fun w => (layer_scalar hn (h.nonneg w) (h.unit w)).1)
    (h.power_integrable hn) (fun w => (layer_scalar hn (h.nonneg w) (h.unit w)).2)
    (fun _ hu => layer_col h n hu)

/-- The reciprocal difference of the two superlevel radii. -/
def gap (V : ℝ → ℝ) (u : ℝ) := 1 / V u - 1 / √(2*u)

/-- The weighted superlevel identity. -/
theorem Layers.weighted {α : ℕ} (h : Layers Φ V) (hα : 2 ≤ α)
    (ht : (fun w => Φ w - Real.exp (-w^2/2)) =O[𝓝 0] (fun w : ℝ => |w|^α))
    (hn : 0 < n) :
    IntegrableOn (fun u => 2*(n:ℝ)*Real.exp (-(n:ℝ)*u)*gap V u) (Ioi 0) ∧
      -(∫ w, centralKernel Φ n w) =
        ∫ u in Ioi (0:ℝ), 2*(n:ℝ)*Real.exp (-(n:ℝ)*u)*gap V u := by
  have hg (w : ℝ) := layer_scalar hn (Real.exp_pos (-w^2/2)).le
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w]))
  have hp (w : ℝ) := layer_scalar hn (h.nonneg w) (h.unit w)
  have hΦle (w : ℝ) : |Φ w| ≤ 1 := (abs_of_nonneg (h.nonneg w)).trans_le (h.unit w)
  rw [← integral_neg]
  refine exchange (fun w u => (layer n (Real.exp (-w^2/2)) u - layer n (Φ w) u) / w^2)
    (fun w => -centralKernel Φ n w) _ ?_ ?_ ?_
    (centralKernel_integrable hα Φ h.continuous hΦle ht n).neg ?_
    (fun _ hu => layer_weighted_col h n hu)
  · exact ((layer_measurable (f := fun w => Real.exp (-w^2/2)) (by fun_prop) n).sub
      (layer_measurable h.continuous n)).div (measurable_fst.pow_const _)
  · exact fun w u => div_nonneg (sub_nonneg.mpr (layer_mono n u (h.gaussian w))) (sq_nonneg _)
  · exact fun w => (((hg w).1.sub (hp w).1).div_const _)
  · intro w
    rw [integral_div, integral_sub (hg w).1 (hp w).1, (hg w).2, (hp w).2,
      ← Real.exp_nat_mul,
      show (n:ℝ)*(-w^2/2) = -(n:ℝ)*w^2/2 by ring]
    simp only [centralKernel]
    ring

end AbsoluteMoment.Atomic.Central

