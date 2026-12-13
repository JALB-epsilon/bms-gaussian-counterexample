import AnalyticWindow
import WeightedPerturbation

/-! # Construction of the real family and the return lemma -/
open Set Real Complex Filter MeasureTheory Metric
open AbsoluteMoment.Atomic AbsoluteMoment.Atomic.Construction
open FiveConvolution PoissonLaw WeightedPerturbation AnalyticWindow ReturnBridge
open AtomicMellin (Units₅ Sites padicZ rho coefficient)
open ContinuousMellin (Samples adjustedRate)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace ReturnLaw
local notation "H" => FiveResidue

variable (η : Measure Units₅)

/-- The analytic correction divided by z², with its removable value at the origin.
The Fourier conditions are imposed on the original correction z² β(z). -/
structure Beta (J : ℝ) (D : ℂ → Samples) (β : ℂ → Row) (r C : ℝ) : Prop where
  radius : 0 < r
  constant : 0 < C
  diff : ∀ x, DifferentiableOn ℂ (fun z => β z x) (ball 0 r)
  bound : ∀ z ∈ ball (0:ℂ) r, Dominated J C (β z)
  real : ∀ z : ℝ, (z:ℂ) ∈ ball (0:ℂ) r → RealRow (β z)
  even : ∀ z ∈ ball (0:ℂ) r, β (-z) = β z
  zero : ∀ z ∈ ball (0:ℂ) r, z^2 * fourier (β z) 0 = 0
  formula : ∀ z ∈ ball (0:ℂ) r, ∀ (g : ℕ) (m : Sites 5),
    z^2 * fourier (β z) (5^g * m.val) =
      (↑(rho 5 J ^ g):ℂ) * (adjustedRate η J (D z) g m - padicZ η J m)

def constant (J C lo hi : ℝ) : ℝ :=
  2 * growth J C * upperConstant J hi / ((2*π)^2 * lowerConstant J lo)

lemma constant_pos {J C lo : ℝ} (hp : Summable (P J)) (hc : 0 < C)
    (hl : 0 < lo) (hi : ℝ) : 0 < constant J C lo hi := by
  have h₁ := growth_pos hp hc
  have h₂ := upperConstant_pos J hi
  have h₃ := lowerConstant_pos J hl
  unfold constant
  positivity

variable (j : ℕ) (β : ℂ → Row) (σ : ℝ)

def base (x : H) : ℝ := law η (order j) (amplitude σ) x

def complexBase (x : H) : ℂ := base η j σ x

def series (w : ℂ) : Row :=
  quotient (β (argAt σ w)) (complexBase η j σ) (stepAt σ w)

def values (w : ℂ) : Row :=
  corrected (β (argAt σ w)) (complexBase η j σ) (stepAt σ w)

def masses (v : ℝ) (x : H) : ℝ := (values η j β σ (clip σ v) x).re

def denominator (x : H) : ℝ := (2*π)^2 * base η j σ x * (amplitude σ)^(exponent j)

def modifier (x : H) (w : ℂ) : ℂ :=
  -(amplitude σ:ℂ) * series η j β σ w x / denominator η j σ x

def multipliers (x : H) : ℝ → ℝ := restrictRe (modifier η j β σ x)

structure Good (D : ℂ → Samples) (r C lo hi : ℝ) : Prop where
  cyl : CylinderBounds η lo hi
  beta : Beta η (order j) D β r C
  safe : Safe j r (growth (order j) C) (constant (order j) C lo hi) σ

variable {η j β σ} {D : ℂ → Samples} {r C lo hi : ℝ}
variable (h : Good η j β σ D r C lo hi) [IsProbabilityMeasure η]

include h

omit [IsProbabilityMeasure η] in
lemma Good.sigma_pos : 0 < σ := zero_lt_one.trans_le h.safe.large

omit [IsProbabilityMeasure η] in
lemma Good.amp_pos : 0 < amplitude σ := zero_lt_one.trans_le h.safe.amp

lemma Good.summable : Summable (P (order j)) := h.cyl.summable_P (order_pos j)

lemma Good.constant_pos : 0 < constant (order j) C lo hi :=
  ReturnLaw.constant_pos h.summable h.beta.constant h.cyl.lo_pos hi

lemma Good.base_pos (x : H) : 0 < base η j σ x :=
  h.cyl.law_positive (order_pos j) h.safe.amp x

lemma Good.denom_pos (x : H) : 0 < denominator η j σ x :=
  mul_pos (mul_pos (by positivity) (h.base_pos x)) (Real.rpow_pos_of_pos h.amp_pos _)

lemma Good.base_bound : Dominated (order j) (upperConstant (order j) hi * amplitude σ)
    (complexBase η j σ) := by
  intro x
  rw [complexBase, Complex.norm_of_nonneg (h.base_pos x).le]
  exact h.cyl.law_upper (order_pos j) h.safe.amp x

lemma Good.base_total : HasSum (complexBase η j σ) 1 := by
  simpa only [Complex.ofReal_one] using Complex.hasSum_ofReal.mpr
    (law_mass η (order_pos j) h.amp_pos.le).total

omit [IsProbabilityMeasure η] in
lemma Good.beta_diff (x : H) :
    DifferentiableOn ℂ (fun w => β (argAt σ w) x) (region (window σ)) :=
  (h.beta.diff x).comp (argAt_diff σ).differentiableOn h.safe.disk

omit [IsProbabilityMeasure η] in
lemma Good.beta_bound (w : ℂ) (hw : w ∈ region (window σ)) :
    Dominated (order j) C (β (argAt σ w)) :=
  h.beta.bound _ (h.safe.disk _ hw)

theorem Good.series_diff (x : H) :
    DifferentiableOn ℂ (fun w => series η j β σ w x) (region (window σ)) :=
  quotient_diff (order_pos j) h.summable (region_open _) h.beta_bound h.base_bound
    h.beta_diff (stepAt_diff σ).differentiableOn h.safe.step x

theorem Good.series_bound (w : ℂ) (hw : w ∈ region (window σ)) :
    Dominated (order j) (2 * growth (order j) C * (upperConstant (order j) hi * amplitude σ))
      (series η j β σ w) :=
  quotient_bound (order_pos j) h.summable (h.beta_bound w hw) h.base_bound (h.safe.step w hw)

lemma Good.modifier_diff (x : H) :
    DifferentiableOn ℂ (modifier η j β σ x) (region (window σ)) :=
  ((differentiableOn_const _).mul (h.series_diff x)).div_const _

lemma Good.values_diff (x : H) :
    DifferentiableOn ℂ (fun w => values η j β σ w x) (region (window σ)) :=
  (differentiableOn_const _).add ((stepAt_diff σ).differentiableOn.mul (h.series_diff x))

lemma Good.denom_lower (x : H) : (2*π)^2 * lowerConstant (order j) lo *
    P (order j) x * amplitude σ ^ 2 ≤ denominator η j σ x := by
  have ht := h.amp_pos
  have he : amplitude σ^(-(order j/2)) * amplitude σ^(exponent j) = amplitude σ ^ 2 := by
    rw [← Real.rpow_add ht, exponent, show -(order j/2) + (2 + order j/2) = (2:ℝ) by ring,
      Real.rpow_two]
  rw [← he, denominator]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.cyl.law_lower (order_pos j) h.safe.amp x)
      (sq_nonneg (2*π))) (Real.rpow_nonneg ht.le (exponent j)))
  exact le_of_eq (by ring)

theorem Good.modifier_bound (x : H) (w : ℂ) (hw : w ∈ region (window σ)) :
    ‖modifier η j β σ x w‖ ≤ constant (order j) C lo hi := by
  rw [modifier, norm_div, norm_mul, norm_neg, Complex.norm_of_nonneg h.amp_pos.le,
    Complex.norm_of_nonneg (h.denom_pos x).le, div_le_iff₀ (h.denom_pos x)]
  refine (mul_le_mul_of_nonneg_left (h.series_bound w hw x) h.amp_pos.le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (h.denom_lower x) h.constant_pos.le))
  unfold constant
  have hl := lowerConstant_pos (order j) h.cyl.lo_pos
  exact le_of_eq (by field_simp)

theorem Good.regular (x : H) :
    Multiplier (smooth j) (window σ) ((smooth j).factorial * constant (order j) C lo hi)
      (multipliers η j β σ x) :=
  multiplier_of_disk h.safe.wide h.constant_pos.le (h.modifier_diff x) (h.modifier_bound x) _

/-! ## Positivity, continuity and mass of the real family -/

omit [IsProbabilityMeasure η] in
lemma Good.clip_zero : clip σ 0 = 0 := by
  simpa using clip_div h.sigma_pos (show |(0:ℝ)| ≤ window σ by simpa using h.safe.wide.le)

omit [IsProbabilityMeasure η] in
lemma Good.origin (x : H) : masses η j β σ 0 x = base η j σ x := by
  rw [masses, h.clip_zero, values, corrected, show stepAt σ (↑(0:ℝ)) = 0 by simp [stepAt,argAt],
    zero_mul, add_zero, complexBase, Complex.ofReal_re]

theorem Good.ratio (x : H) (w : ℝ) (hw : |w| ≤ window σ) :
    masses η j β σ (w/σ) x / masses η j β σ 0 x =
      1 + small j σ * w^2 * multipliers η j β σ x w := by
  have hs : stepAt σ w = (↑(-amplitude σ * (w/σ/(2*π))^2 : ℝ) : ℂ) := by
    rw [stepAt, argAt_real, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  rw [h.origin, masses, clip_div h.sigma_pos hw]
  change ((complexBase η j σ x) + stepAt σ w * series η j β σ w x).re / _ = _
  rw [hs, Complex.add_re, complexBase, Complex.ofReal_re, Complex.re_ofReal_mul,
    multipliers, restrictRe, modifier, Complex.div_ofReal_re, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul, denominator, small]
  have hp := h.sigma_pos
  have ha := h.amp_pos
  have hb := h.base_pos x
  field_simp

omit [IsProbabilityMeasure η] in
lemma Good.clipped (v : ℝ) (x : H) :
    masses η j β σ (clip σ v / σ) x = masses η j β σ v x := by
  rw [masses, clip_div h.sigma_pos (clip_abs h.safe.wide v), masses]

theorem Good.positive (v : ℝ) (x : H) : 0 < masses η j β σ v x := by
  let w := clip σ v
  have hw : |w| ≤ window σ := clip_abs h.safe.wide _
  have hm := h.ratio x w hw
  rw [h.clipped, h.origin] at hm
  have hu : |multipliers η j β σ x w| ≤ constant (order j) C lo hi :=
    (Complex.abs_re_le_norm _).trans (h.modifier_bound x w (region_mem hw))
  have hs : 0 ≤ small j σ := by
    have ha := h.amp_pos
    unfold small
    positivity
  have ht := h.safe.positive w hw
  have hj := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 (mul_nonneg hs (sq_nonneg w))
  apply (div_pos_iff_of_pos_right (h.base_pos x)).mp
  rw [hm]
  linarith

omit [IsProbabilityMeasure η] in
lemma Good.values_real (w : ℝ) (hw : |w| ≤ window σ) : RealRow (values η j β σ w) := by
  have he := h.safe.disk _ (region_mem hw)
  rw [argAt_real] at he
  refine corrected_real ?_ (fun x => Complex.conj_ofReal _) (stepAt_real _ _)
  rw [argAt_real]
  exact h.beta.real _ he

omit [IsProbabilityMeasure η] in
lemma Good.masses_cast (v : ℝ) (x : H) :
    (masses η j β σ v x : ℂ) = values η j β σ (clip σ v) x := by
  obtain ⟨a,ha⟩ := Complex.conj_eq_iff_real.mp (h.values_real _ (clip_abs h.safe.wide v) x)
  rw [masses, ha, Complex.ofReal_re]

lemma Good.values_total (w : ℂ) (hw : w ∈ region (window σ)) :
    HasSum (values η j β σ w) 1 := by
  refine corrected_hasSum (order_pos j) h.summable (h.beta_bound w hw) h.base_bound
    (h.safe.step w hw) h.base_total ?_
  rw [stepAt, mul_assoc, h.beta.zero _ (h.safe.disk _ hw), mul_zero]

theorem Good.mass (v : ℝ) : HasSum (masses η j β σ v) 1 := by
  rw [← Complex.hasSum_ofReal, Complex.ofReal_one]
  simp_rw [h.masses_cast]
  exact h.values_total _ (region_mem (clip_abs h.safe.wide _))

theorem Good.continuous (x : H) : Continuous (fun v => masses η j β σ v x) := by
  have hc := (h.values_diff x).continuousOn.comp_continuous
    (Complex.continuous_ofReal.comp (clip_continuous σ))
    (fun v => region_mem (clip_abs h.safe.wide v))
  exact Complex.continuous_re.comp hc

omit [IsProbabilityMeasure η] in
theorem Good.even (v : ℝ) (x : H) : masses η j β σ (-v) x = masses η j β σ v x := by
  rw [masses, masses, clip_neg h.safe.wide, Complex.ofReal_neg, values, values,
    argAt_neg, stepAt_neg, h.beta.even _ (h.safe.disk _ (region_mem (clip_abs h.safe.wide v)))]

theorem Good.data : ResidueData (masses η j β σ) :=
  ⟨h.positive, h.mass, h.continuous, h.even⟩

/-! ## Nonzero frequencies and the return estimates -/

theorem Good.source : Source η (order j) σ D (masses η j β σ) := by
  intro v hv g m
  let w := clip σ v
  have hw : (w:ℂ) ∈ region (window σ) := region_mem (clip_abs h.safe.wide _)
  have hz : argAt σ w = (↑(v/(2*π):ℝ) : ℂ) := by
    rw [argAt_real, show w = σ*v from clip_window h.sigma_pos hv,
      mul_div_cancel_left₀ _ h.sigma_pos.ne']
  have he (q : ℤ) : residueTransform (masses η j β σ) q v =
      fourier (values η j β σ w) q := by
    exact tsum_congr fun x => by rw [h.masses_cast]; rfl
  have hbase : fourier (complexBase η j σ) (5^g * m.val) =
      cexp (-(amplitude σ * (↑(rho 5 (order j) ^ g) : ℂ) * padicZ η (order j) m)) :=
    law_transform η (order_pos j) h.amp_pos.le g m
  have hcorr := h.beta.formula _ (h.safe.disk _ hw) g m
  dsimp only
  rw [he, values, fourier_corrected (order_pos j) h.summable (h.beta_bound w hw)
    h.base_bound (h.safe.step w hw), hbase, ← Complex.exp_add, stepAt,
    mul_assoc, hcorr, hz]
  congr 1
  ring

omit h

variable {lam K U : ℝ} {B : ℝ → ℝ}

/-- The analytic inputs yield the actual three-estimates interface. The constants
are independent of σ, the time n, the displacement v and the residue x. -/
theorem returns (hp : PowerData η (order j) lam K U B D) (hl : 0 < lam)
    (hm : ∃ m, (padicZ η (order j) m).im ≠ 0) (hcyl : CylinderBounds η lo hi)
    (hβ : Beta η (order j) D β r C) : ReturnsLemma j := by
  obtain ⟨hD,hr⟩ := hp.returns hl hm
  have hs := hcyl.summable_P (order_pos j)
  have hc := constant_pos hs hβ.constant hcyl.lo_pos hi
  refine ⟨coefficient 5 (order j) lam, tailConstant (order j),
    (smooth j).factorial * constant (order j) C lo hi, hD,
    tailConstant_nonneg _, by positivity, ?_⟩
  filter_upwards [hr, eventually_safe j hβ.radius (growth_pos hs hβ.constant).le hc.le]
    with σ hσ hw
  have hgood : Good η j β σ D r C lo hi := ⟨hcyl, hβ, hw⟩
  obtain ⟨hnr,hbound⟩ := hσ _ hgood.data hgood.source
  refine ⟨masses η j β σ, multipliers η j β σ, hgood.data, hnr, ?_, hgood.ratio, hgood.regular⟩
  intro n hn v hv
  rw [neg_mul, scale_error hgood.sigma_pos]
  exact (hbound n hn v hv).2

#print axioms Good.series_diff
#print axioms Good.modifier_bound
#print axioms Good.regular
#print axioms Good.ratio
#print axioms Good.positive
#print axioms Good.mass
#print axioms Good.data
#print axioms Good.source
#print axioms returns
end ReturnLaw
