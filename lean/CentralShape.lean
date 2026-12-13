import CentralEquation
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Exact factorization for the Fourier estimates

Use x = w / W, q₁ = a W^p and q₂ = a W^(p+2)/2, where
a = κ / 2^(J+1). Two divided differences factor the entire perturbation
as a multiple of |w|^(p+2) times a Gaussian and a smooth function of
(q₁, q₂, |x|). This puts the required derivative bounds on a compact set.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate ContDiff
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open Construction ReturnBridge


def gauss (w : ℝ) := Real.exp (-(1/2)*w^2)

def width (T : ℝ) := 2*√T

def cutoff (x : ℝ) := Real.smoothTransition (3 - 4*x^2)

def params (p : ℕ) (a W : ℝ) : ℝ × ℝ := (a*W^p, a/2*W^(p+2))

def shape (p : ℕ) (D : ℝ → ℝ) (q : ℝ × ℝ) (x : ℝ) : ℝ :=
  cutoff x * (dslope D 0 (q.1*x^p) *
    dslope Real.exp 0 (-(q.2*x^(p+2))*dslope D 0 (q.1*x^p)))

def terms (k : ℕ) (f : ℝ → ℝ) (w : ℝ) := w^k * gauss w * f w

def stretch (f : ℝ → ℝ) (W w : ℝ) := f (w/W)

variable {J R κ T : ℝ} {p : ℕ} {D : ℝ → ℝ}

lemma cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma cutoff_ev (x : ℝ) : cutoff (-x) = cutoff x := by simp [cutoff]

lemma cutoff_zero {x : ℝ} (hx : 3/4 ≤ x^2) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutoff_one {x : ℝ} (hx : x^2 ≤ 1/2) : cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma shape_zero {x : ℝ} (hx : 3/4 ≤ x^2) (p : ℕ) (D : ℝ → ℝ) (q : ℝ × ℝ) :
    shape p D q x = 0 := by rw [shape, cutoff_zero hx, zero_mul]

lemma shape_origin (h : Branch J p D R) (hp : 0 < p) (q : ℝ × ℝ) :
    shape p D q 0 = 2*moments J 0 := by
  simp [shape, zero_pow hp.ne', dslope_same, cutoff_one (x := 0) (by norm_num),
    h.tangent.deriv, (Real.hasDerivAt_exp _).deriv]

lemma width_sq (hT : 0 < T) : width T ^ 2 = 4*T := by
  rw [width, mul_pow, Real.sq_sqrt hT.le]
  ring

lemma width_pos (hT : 0 < T) : 0 < width T := by unfold width; positivity

lemma Data.cutoff_eq (h : Data J p D R κ T) (w : ℝ) :
    Real.smoothTransition (3 - 2*(w^2/2/T)) = cutoff (w/width T) := by
  rw [cutoff, div_pow, width_sq h.Tpos]
  congr 1
  ring

private lemma shape_scale (p : ℕ) (D : ℝ → ℝ) (a : ℝ) {W : ℝ} (hW : 0 < W) (w : ℝ) :
    shape p D (params p a W) (|w| / W) =
      cutoff (w / W) * (dslope D 0 (a*|w|^p) *
        dslope Real.exp 0 (-(a/2*|w|^(p+2))*dslope D 0 (a*|w|^p))) := by
  have he (n : ℕ) (b : ℝ) : b * W^n * (|w|/W)^n = b*|w|^n := by
    rw [div_pow]
    field_simp
  have hc : cutoff (|w|/W) = cutoff (w/W) := by
    simp only [cutoff, div_pow, sq_abs]
  simp only [shape, params, he, hc]

private lemma profile_expansion (h : Data J p D R κ T) (w : ℝ) :
    Real.exp (-exponent J D κ (w^2/2)) =
      gauss w * (1 + (-(scale J κ/2*|w|^(p+2)) * dslope D 0 (scale J κ*|w|^p)) *
        dslope Real.exp 0 (-(scale J κ/2*|w|^(p+2))*dslope D 0 (scale J κ*|w|^p))) := by
  let z := scale J κ * |w|^p
  let t := -(scale J κ/2*|w|^(p+2)) * dslope D 0 z
  have hz : z * dslope D 0 z = D z - 1 := by
    simpa only [sub_zero, smul_eq_mul, h.branch.origin] using sub_smul_dslope D 0 z
  have ht : t * dslope Real.exp 0 t = Real.exp t - 1 := by
    simpa only [sub_zero, smul_eq_mul, Real.exp_zero] using sub_smul_dslope Real.exp 0 t
  have ht' : -(1/2)*w^2+t = -exponent J D κ (w^2/2) := by
    rw [exponent, scaled_argument h.order]
    have he : t = -(w^2/2) * (z * dslope D 0 z) := by
      unfold t
      rw [pow_add, sq_abs]
      unfold z
      ring
    rw [he,hz]
    change _ = -(w^2/2 * D z)
    ring
  change _ = gauss w * (1 + t * dslope Real.exp 0 t)
  rw [ht, add_sub_cancel, gauss, ← Real.exp_add, ht']

/-- Exact expansion, with the smooth factor evaluated only on a compact set. -/
theorem Data.decomposition (h : Data J p D R κ T) (w : ℝ) :
    profile J D κ T w =
      terms 0 (stretch cutoff (width T)) w -
      scale J κ/2 * terms (p+2)
        (stretch (shape p D (params p (scale J κ) (width T))) (width T)) |w| := by
  have hg : gauss |w| = gauss w := by simp only [gauss, sq_abs]
  rw [profile, profileY, h.cutoff_eq, profile_expansion h, terms, terms, stretch, stretch,
    shape_scale _ _ _ (width_pos h.Tpos), hg]
  ring


/-- The divided difference of an analytic function is analytic at its center. -/
lemma divided_analytic {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨_,hp⟩ := hf
  exact hp.has_fpower_series_dslope_fslope.analyticAt

private lemma divided_exp (x : ℝ) : AnalyticAt ℝ (dslope Real.exp 0) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact divided_analytic analyticAt_rexp
  have ha : AnalyticAt ℝ (fun t => (Real.exp t - 1) / t) x :=
    (analyticAt_rexp.sub analyticAt_const).div analyticAt_id hx
  apply ha.congr
  filter_upwards [eventually_ne_nhds hx] with t ht
  simp only [dslope_of_ne _ ht, slope_def_field, sub_zero, Real.exp_zero]

/-- Smooth parameters on a compact box suffice for all Fourier estimates. -/
def box (b : ℝ) := Icc (0:ℝ) b ×ˢ Icc (0:ℝ) 1

lemma box_compact (b : ℝ) : IsCompact (box b) := isCompact_Icc.prod isCompact_Icc

abbrev Domain := (ℝ × ℝ) × ℝ

lemma Branch.shape_regular (h : Branch J p D R) :
    ∃ b : ℝ, 0 < b ∧ ∀ q ∈ box b, ∀ x ∈ Icc (-1:ℝ) 1,
      ContDiffAt ℝ ∞ (Function.uncurry (shape p D)) (q,x) := by
  have ha := divided_analytic (h.analytic 0 ⟨le_rfl,h.pos.le⟩)
  obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  refine ⟨ε/2,half_pos hε,?_⟩
  intro q hq x hx
  let U : Domain → ℝ := fun t => t.1.1*t.2^p
  let L : Domain → ℝ := fun t => dslope D 0 (U t)
  let Y : Domain → ℝ := fun t => -(t.1.2*t.2^(p+2))*L t
  have hz : dist (U (q,x)) 0 < ε := by
    change dist (q.1*x^p) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hq.1.1, abs_pow]
    apply lt_of_le_of_lt (mul_le_of_le_one_right hq.1.1
      (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)))
    linarith [hq.1.2]
  have hL : ContDiffAt ℝ ∞ L (q,x) :=
    (hδ hz).contDiffAt.comp (q,x) (show ContDiffAt ℝ ∞ U (q,x) by unfold U; fun_prop)
  have hY : ContDiffAt ℝ ∞ Y (q,x) :=
    (show ContDiffAt ℝ ∞ (fun t : Domain => -(t.1.2*t.2^(p+2))) (q,x) by fun_prop).mul hL
  exact (cutoff_smooth.contDiffAt.comp _ contDiffAt_snd).mul
    (hL.mul ((divided_exp (Y (q,x))).contDiffAt.comp _ hY))

end AbsoluteMoment.Atomic.Central
