import CentralConclusion
import CentralCoefficient
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Central asymptotics in Sections 1 and 3

The same analytic branch and the same profile as in Lemma 2.2 give a
negative leading term at zero. Domination by the Gaussian then identifies
the integral of the powers. All limits in the observation count hold at
fixed scale σ.
-/

open MeasureTheory Filter Set Real Asymptotics
open scoped Topology
open AbsoluteMoment.Atomic AbsoluteMoment.Atomic.Construction AbsoluteMoment.Atomic.Central

noncomputable section
namespace CentralLimit

variable {J R κ T cD σ : ℝ} {p j : ℕ} {D : ℝ → ℝ}

/-- The positive coefficient c_J κ of the loss at the origin. -/
def loss (J κ : ℝ) : ℝ :=
  κ / (2 : ℝ)^(J+1) * (2 * Real.Gamma (3/2) / Real.Gamma (J + 3/2))

theorem loss_pos (hJ : 0 < J) (hκ : 0 < κ) : 0 < loss J κ := by
  have := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 3/2)
  have := Real.Gamma_pos_of_pos (show 0 < J + 3/2 by positivity)
  unfold loss
  positivity

/-- The local equivalent uses the coefficient of the actual profile in Section 3. -/
theorem profile_loss (h : Data J p D R κ T) :
    (fun w => profile J D κ T w - Real.exp (-w^2/2)) ~[𝓝 0]
      (fun w : ℝ => -loss J κ * |w|^(p+2)) := by
  let q := params p (Central.scale J κ) (width T)
  let v := fun w : ℝ => |w| / width T
  have hv : Tendsto v (𝓝 0) (𝓝 0) := by
    simpa [v] using (show Continuous v by unfold v; fun_prop).tendsto 0
  have hp : Tendsto (fun w => q.1 * v w ^ p) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow h.ppos.ne'] using (hv.pow p).const_mul q.1
  have hd := (divided_analytic (h.branch.analytic 0 ⟨le_rfl,h.branch.pos.le⟩)).continuousAt
  have hl := hd.tendsto.comp hp
  have hs : Tendsto (fun w => -(q.2 * v w ^ (p+2)) * dslope D 0 (q.1 * v w ^ p))
      (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (((hv.pow (p+2)).const_mul q.2).neg.mul hl)
  have he := (divided_analytic analyticAt_rexp).continuousAt.tendsto.comp hs
  have hshape : Tendsto (fun w => shape p D q (v w)) (𝓝 0) (𝓝 (shape p D q 0)) := by
    simpa [shape, Function.comp_def,zero_pow h.ppos.ne'] using
      ((cutoff_smooth.continuous.tendsto 0).comp hv).mul (hl.mul he)
  rw [shape_origin h.branch h.ppos] at hshape
  have hg : Tendsto (fun w : ℝ => gauss |w|) (𝓝 0) (𝓝 1) := by
    simpa [gauss] using (show Continuous (fun w : ℝ => gauss |w|) by unfold gauss; fun_prop).tendsto 0
  have hm := moments_pos h.branch.Jge 0
  have H := (hg.mul hshape).div_const (2 * moments J 0)
  rw [one_mul,div_self (by positivity)] at H
  refine isEquivalent_iff_exists_eq_mul.mpr ⟨_,H,?_⟩
  have hz : ∀ᶠ w : ℝ in 𝓝 0, (w / width T)^2 ≤ 1/2 :=
    (show Continuous (fun w : ℝ => (w / width T)^2) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by norm_num))
  filter_upwards [hz] with w hw
  rw [Pi.mul_apply, h.decomposition, terms, terms, stretch, cutoff_one hw,
      pow_zero, one_mul, mul_one, loss, ← moments_zero_eq (show 0 < J by linarith [h.branch.Jge])]
  have hgauss : gauss w = Real.exp (-w^2/2) := by unfold gauss; congr 1; ring
  rw [hgauss]
  unfold q v stretch Central.scale
  field_simp
  ring

/-- At fixed x, the rescaled point eventually falls below the cutoff. -/
theorem scaled_pointwise (h : Data J p D R κ T) (x : ℝ) :
    Tendsto (fun n : ℕ => profile J D κ T (x / √(n:ℝ)) ^ n) atTop (𝓝 (gauss x)) := by
  let y := fun n : ℕ => (x / √(n:ℝ))^2/2
  have ht : Tendsto (fun n : ℕ => x / √(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hy : Tendsto y atTop (𝓝 0) := by simpa [y] using (ht.pow 2).div_const 2
  have hk : Tendsto (fun n => κ * y n ^ (J+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow h.dpos.ne'] using
      (((Real.continuous_rpow_const h.dpos.le).tendsto 0).comp hy).const_mul κ
  have hd := h.branch.tangent.continuousAt.tendsto.comp hk
  rw [h.branch.origin] at hd
  have he := (hd.const_mul (-(1/2:ℝ)*x^2)).rexp
  rw [mul_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), hy.eventually (ge_mem_nhds h.Tpos)] with n hn hn'
  change Real.exp (_ * D (κ * y n ^ (J+1))) = profileY J D κ T (y n) ^ n
  rw [h.profileY_eq hn', ← Real.exp_nat_mul, Central.exponent]
  have hs : (n : ℝ) * y n = x^2 / 2 := by
    unfold y
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
  congr 1
  linear_combination (D (κ * y n ^ (J+1))) * hs

/-- Gaussian domination is uniform over all positive observation counts. -/
theorem scaled_bound (h : Data J p D R κ T) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ‖profile J D κ T (x / √(n:ℝ)) ^ n‖ ≤ gauss x := by
  have h0 : 0 ≤ profile J D κ T (x / √(n:ℝ)) := profileY_nonneg _ _ _ _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
  apply (pow_le_pow_left₀ h0 (h.gaussian _) n).trans_eq
  rw [← Real.exp_nat_mul, gauss, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have : 0 < (n:ℝ) := by exact_mod_cast hn
  congr 1
  field_simp

/-- The change of variables x = √n w and dominated convergence give the exact constant. -/
theorem mass_limit (h : Data J p D R κ T) :
    Tendsto (fun n : ℕ => √(n:ℝ) * ∫ w, profile J D κ T w ^ n)
      atTop (𝓝 (√(2*π))) := by
  let f := fun (n : ℕ) (x : ℝ) => profile J D κ T (x / √(n:ℝ)) ^ n
  have hlim : Tendsto (fun n => ∫ x, f n x) atTop (𝓝 (∫ x, gauss x)) := by
    apply tendsto_integral_filter_of_dominated_convergence gauss
    · exact Eventually.of_forall fun n =>
        ((h.continuous.comp (continuous_id.div_const _)).pow n).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact ae_of_all _ (scaled_bound h hn)
    · exact integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    · exact ae_of_all _ (scaled_pointwise h)
  have hg : (∫ x, gauss x) = √(2*π) := by
    unfold gauss
    rw [integral_gaussian]
    congr 1
    ring
  rw [hg] at hlim
  apply hlim.congr'
  filter_upwards with n
  simpa only [f, abs_of_nonneg (Real.sqrt_nonneg _), smul_eq_mul] using
    Measure.integral_comp_div (fun w => profile J D κ T w ^ n) (√(n:ℝ))

/-- The residual in (2.5) is exponentially small after multiplication by n^(J+1/2). -/
private theorem error_limit {Φ : ℝ → ℝ} (hc : Core j cD σ Φ) (hσ : 1 < σ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(order j + 1/2) *
      ((∫ w, centralKernel Φ n w) +
        kappa j cD σ * (n:ℝ)^(-order j) * (∫ w, Φ w ^ n))) atTop (𝓝 0) := by
  have hs := zero_lt_one.trans hσ
  have hl := Real.log_pos hσ
  have hex := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (order j + 1/2)
    (25 * Real.log σ) (by positivity)).comp tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hex
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply, sub_zero, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (order j + 1/2))]
  rw [show -(25 * Real.log σ) * n = -((↑(25*n) : ℝ) * Real.log σ) by push_cast; ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs, ← one_div]
  exact mul_le_mul_of_nonneg_left (hc.equation n hn) (by positivity)

/-- The signed central integral in w coordinates. -/
theorem signed_limit
    (h : Data (order j) (power j) D R (kappa j cD σ) (height σ))
    (hc : Core j cD σ (center j D cD σ)) (hσ : 1 < σ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(order j + 1/2) *
      ∫ w, centralKernel (center j D cD σ) n w)
        atTop (𝓝 (-kappa j cD σ * √(2*π))) := by
  have hm : Tendsto (fun n : ℕ => √(n:ℝ) * ∫ w, center j D cD σ w ^ n)
      atTop (𝓝 (√(2*π))) := mass_limit h
  have H := (error_limit hc hσ).sub (hm.const_mul (kappa j cD σ))
  rw [zero_sub, ← neg_mul] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hpow : (n:ℝ)^(order j + 1/2) * (n:ℝ)^(-order j) = √(n:ℝ) := by
    rw [← Real.rpow_add (by positivity),Real.sqrt_eq_rpow]
    congr 1
    ring
  rw [← hpow]
  ring

/-- The constant D_σ in Section 2.3 includes the inverse-square frequency scale. -/
def returnConstant (j : ℕ) (cD σ : ℝ) : ℝ :=
  cD / (4*π^2 * (ReturnBridge.amplitude σ)^(order j))

/-- The first integral of (2.2) in its original variable v. -/
def centralIntegral (Φ : ℝ → ℝ) (σ : ℝ) (n : ℕ) : ℝ :=
  ∫ v : ℝ, (Φ (σ*v)^n - Real.exp (-(n:ℝ) * σ^2 * v^2 / 2)) / v^2

theorem central_limit
    (h : Data (order j) (power j) D R (kappa j cD σ) (height σ))
    (hc : Core j cD σ (center j D cD σ)) (hσ : 1 < σ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(order j + 1/2) *
      centralIntegral (center j D cD σ) σ n)
        atTop (𝓝 (-returnConstant j cD σ * √(2*π) / σ)) := by
  have hs := zero_lt_one.trans hσ
  have H := (signed_limit h hc hσ).mul_const σ
  have he : kappa j cD σ * σ = returnConstant j cD σ / σ := by
    have ha : 0 < ReturnBridge.amplitude σ := by
      have := Real.log_pos hσ
      unfold ReturnBridge.amplitude
      positivity
    unfold kappa returnConstant
    field_simp
  rw [show -kappa j cD σ * √(2*π) * σ = -returnConstant j cD σ * √(2*π) / σ by
    linear_combination -(√(2*π)) * he] at H
  apply H.congr'
  filter_upwards with n
  have hu := centralU_scaled hs (center j D cD σ) n
  rw [centralU, div_eq_iff hs.ne'] at hu
  simp only [defect, ← Complex.ofReal_pow, Complex.ofReal_re] at hu
  unfold centralIntegral
  rw [hu]
  ring

/-- For every allowable order, the same branch and profiles provide all of
Lemma 2.2, the local equivalent in the introduction and both integral limits. -/
theorem central_asymptotics (hj : 1 ≤ j) :
    ∃ D R, Branch (order j) (power j) D R ∧ ∀ cD : ℝ, 0 < cD →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ σ in atTop,
        1 < σ ∧ CentralEstimates j cD c C σ (center j D cD σ) ∧
        0 < loss (order j) (kappa j cD σ) ∧
        ((fun w => center j D cD σ w - Real.exp (-w^2/2)) ~[𝓝 0]
          (fun w : ℝ => -loss (order j) (kappa j cD σ) * |w|^(alpha j))) ∧
        Tendsto (fun n : ℕ => √(n:ℝ) * ∫ w, center j D cD σ w ^ n)
          atTop (𝓝 (√(2*π))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(order j + 1/2) *
          centralIntegral (center j D cD σ) σ n)
          atTop (𝓝 (-returnConstant j cD σ * √(2*π) / σ)) := by
  obtain ⟨D,R,h,hcore⟩ := central_equation hj
  refine ⟨D,R,h,?_⟩
  intro cD hD
  obtain ⟨c,C,hc,hC,hest⟩ := branch_estimates h hD
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [eventual_data h hD, hcore cD hD, hest] with σ hs hk he
  exact ⟨hs.2.2.1, he, loss_pos (order_pos j) hs.1.pos, profile_loss hs.1,
    mass_limit hs.1, central_limit hs.1 hk hs.2.2.1⟩

#print axioms profile_loss
#print axioms mass_limit
#print axioms central_limit
#print axioms central_asymptotics

end CentralLimit
