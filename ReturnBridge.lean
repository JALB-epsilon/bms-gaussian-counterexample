import ContinuousMellin
import IntervalSplit
import ExplicitRows

open Set Real Complex MeasureTheory Filter TopologicalSpace
open scoped Topology
open AtomicMellin ContinuousMellin
open AbsoluteMoment.Atomic hiding scale

noncomputable section
namespace ReturnBridge


/-! ## Nonnegative scales and nonzero integer frequencies -/

def kept : Set Index := {i | 0 ≤ i.1}

def pin (i : ↥kept) : {q : ℤ // q ≠ 0} := by
  refine ⟨5 ^ i.val.1.toNat * i.val.2.val, mul_ne_zero (by positivity) ?_⟩
  exact fun h => i.val.2.property (h.symm ▸ dvd_zero _)

lemma pin_cast (i : ↥kept) : ((pin i).val : ℚ) = (locate i.val).val := by
  change ((↑((5 : ℤ) ^ i.val.1.toNat * i.val.2.val)) : ℚ) =
    (5 : ℚ) ^ i.val.1 * i.val.2.val
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← zpow_natCast,
    Int.toNat_of_nonneg (show 0 ≤ i.val.1 from i.property)]

theorem pin_bijective : Function.Bijective pin := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply locate_bijective.injective
    apply Subtype.ext
    rw [← pin_cast, ← pin_cast, h]
  · rintro ⟨q,hq⟩
    obtain ⟨m, he, hm⟩ := (Int.finiteMultiplicity_iff.mpr
      ⟨(by decide : (5 : ℤ).natAbs ≠ 1), hq⟩).exists_eq_pow_mul_and_not_dvd
    refine ⟨⟨(↑(multiplicity 5 q), ⟨m,hm⟩), Int.natCast_nonneg _⟩, Subtype.ext ?_⟩
    simpa only [pin, Int.toNat_natCast] using he.symm

def integerEquiv : ↥kept ≃ {q : ℤ // q ≠ 0} := Equiv.ofBijective pin pin_bijective

lemma scale_formula (g : ℤ) : scale g = ((↑((5:ℝ) ^ g) : ℂ) ^ 2)⁻¹ := by
  rw [scale, mul_comm, zpow_mul, zpow_neg, zpow_ofNat, Complex.ofReal_inv, Complex.ofReal_pow]

lemma symmetric_weight (g : ℕ) (m : Site) (x : ℝ) :
    (symWeight (5 ^ g * m.val) x : ℂ) = scale g * ContinuousMellin.cellWeight x g m := by
  have h : (5 : ℂ) ^ g ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp : (5 : ℂ) ^ g * m.val + x =
      (5 : ℂ) ^ g * (m.val + ((5 : ℂ) ^ g)⁻¹ * x) := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  have hn : (5 : ℂ) ^ g * m.val - x =
      (5 : ℂ) ^ g * (m.val - ((5 : ℂ) ^ g)⁻¹ * x) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  rw [symWeight, scale_formula, ContinuousMellin.cellWeight, offset, attenuation,
    if_pos (Int.natCast_nonneg _), zpow_neg, zpow_natCast]
  push_cast
  rw [hp, hn, mul_pow, mul_pow, one_div, one_div, mul_inv, mul_inv]
  ring

variable (η : Measure Units₅) [IsProbabilityMeasure η]
variable {J A t : ℝ} {z : ℂ} {d : Samples}

/-- The actual transform equation on integer frequencies, at one fixed displacement. -/
def Matches (J A : ℝ) (d : Samples) (b : ℤ → ℂ) : Prop :=
  ∀ (g : ℕ) (m : Site), b (5 ^ g * m.val) =
    cexp (-(A * (↑(rho 5 J ^ g) : ℂ) * adjustedRate η J d g m))

omit [IsProbabilityMeasure η] in
lemma term_kept {b : ℤ → ℂ} (h : Matches η J A d b) (n : ℕ) (x : ℝ) (i : ↥kept) :
    b (pin i).val ^ n * (symWeight (pin i).val x : ℂ) =
      weightedTerm η J x d (A*n) i.val := by
  rcases i with ⟨⟨g,m⟩,hg⟩
  change 0 ≤ g at hg
  lift g to ℕ using hg
  simp only [pin, Int.toNat_natCast, weightedTerm, h g m, symmetric_weight, ← Complex.exp_nat_mul,
    zpow_natCast]
  rw [show (n : ℂ) * -(↑A * (↑(rho 5 J ^ g) : ℂ) * adjustedRate η J d g m) =
    -(↑(A*n : ℝ) * (↑(rho 5 J ^ g) : ℂ) * adjustedRate η J d g m) by push_cast; ring]
  ring

omit [IsProbabilityMeasure η] in
theorem symmetric_reindex {b : ℤ → ℝ → ℂ} {v : ℝ}
    (h : Matches η J A d (fun q => b q v)) (n : ℕ) :
    symReturn b n v =
      ∑' i : ↥kept, weightedTerm η J (↑(v / (2 * π)) : ℂ) d (A*n) i.val := by
  let f := fun q : ℤ => if q = 0 then (0:ℂ) else b q v ^ n * (symWeight q (v/(2*π)) : ℂ)
  have hs : Function.support f ⊆ {q : ℤ | q ≠ 0} := by
    intro q hq
    exact fun h => hq (by simp [f,h])
  change (∑' q, f q) = _
  rw [← tsum_subtype_eq_of_support_subset hs]
  change (∑' q : {q : ℤ // q ≠ 0}, f q.val) = _
  rw [← integerEquiv.tsum_eq]
  refine tsum_congr fun i => ?_
  dsimp only [f]
  rw [if_neg (integerEquiv i).property]
  exact term_kept η h n _ i


/-! ## Uniform bound on the omitted scales -/

def tailNorm (J : ℝ) (i : Index) : ℝ :=
  ‖scale i.1 * siteWeight i.2‖ * rexp (-(rho 5 J ^ i.1 / 8))

def tailConstant (J : ℝ) : ℝ := ∑' i : ↥keptᶜ, tailNorm J i.val

lemma tailConstant_nonneg (J : ℝ) : 0 ≤ tailConstant J :=
  tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

theorem summable_tailNorm (hJ : 0 < J) : Summable (tailNorm J) := by
  have hs := summable_Dterm (b := 5) (Z₀ := fun _ => (↑(1/8 : ℝ) : ℂ))
    (by decide) hJ (show (0:ℝ) < 1/8 by norm_num) (fun _ => le_rfl) (show (0:ℝ) < 1 by norm_num)
  refine hs.congr ?_
  rintro ⟨g,m⟩
  have hm : (↑(1 / ((↑(5:ℤ) : ℝ) ^ g * m.val) ^ 2 : ℝ) : ℂ) =
      scale g * siteWeight m := by
    rw [scale_formula, siteWeight]
    push_cast
    ring_nf
  dsimp only [Dterm,tailNorm]
  rw [hm, norm_mul, Complex.norm_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.neg_re, Complex.ofReal_re]
  congr 3
  ring

lemma rho_lt (hJ : 0 < J) : rho 5 J < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (step_pos (by decide) hJ))

lemma rho_pos (J : ℝ) : 0 < rho 5 J := Real.exp_pos _

lemma negative_term_bound (hJ : 0 < J) (hd : Control J d) (ht : 1 ≤ t)
    (z : ℂ) (i : ↥keptᶜ) :
    ‖weightedTerm η J z d t i.val‖ ≤ tailNorm J i.val * rexp (-t / 8) := by
  rcases i with ⟨⟨g,m⟩,hg⟩
  change ¬ 0 ≤ g at hg
  have hg' := lt_of_not_ge hg
  dsimp only [weightedTerm, tailNorm]
  rw [weight_negative z hg' m, ← mul_assoc, norm_mul, Complex.norm_exp, Complex.neg_re,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_assoc ‖scale g * siteWeight m‖, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hr := one_le_zpow_of_nonpos₀ (rho_pos J) (rho_lt hJ).le hg'.le
  have ht' : 0 ≤ t := by linarith
  have hr' : 0 ≤ rho 5 J ^ g := by linarith
  have ha := mul_le_mul_of_nonneg_left (adjustedRate_lower η hJ hd g m).le (mul_nonneg ht' hr')
  nlinarith [le_mul_of_one_le_left hr' ht, le_mul_of_one_le_right ht' hr]

theorem negative_tail_bound (hJ : 0 < J) (hz : ‖z‖ ≤ 1/4) (hd : Control J d) (ht : 1 ≤ t) :
    ‖∑' i : ↥keptᶜ, weightedTerm η J z d t i.val‖ ≤ tailConstant J * rexp (-t / 8) := by
  have hs := (weighted_summable η hJ hz hd (lt_of_lt_of_le zero_lt_one ht)).subtype keptᶜ
  rw [tailConstant, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (negative_term_bound η hJ hd ht z)
    (((summable_tailNorm hJ).subtype keptᶜ).mul_right _))

theorem symReturn_error {b : ℤ → ℝ → ℂ} {v : ℝ} {n : ℕ} (hJ : 0 < J)
    (hz : ‖(↑(v/(2*π)) : ℂ)‖ ≤ 1/4) (hd : Control J d)
    (h : Matches η J A d (fun q => b q v)) (ht : 1 ≤ A*n) :
    ‖symReturn b n v - weightedProfile η J (↑(v/(2*π)) : ℂ) d (A*n)‖ ≤
      tailConstant J * rexp (-(A*n) / 8) := by
  have ht' := lt_of_lt_of_le zero_lt_one ht
  rw [symmetric_reindex η h, ← weighted_reindex η hJ hz hd ht',
    ← (weighted_summable η hJ hz hd ht').of_norm.tsum_subtype_add_tsum_subtype_compl kept,
    sub_add_cancel_left, norm_neg]
  exact negative_tail_bound η hJ hz hd ht

/-! ## Parameters and a neighborhood uniform in the integer time -/

def amplitude (σ : ℝ) : ℝ := 1000 * Real.log σ

def window (σ : ℝ) : ℝ := 16 * √(Real.log σ)

def mainD (J lam σ : ℝ) (n : ℕ) : ℝ :=
  coefficient 5 J lam * (amplitude σ * n) ^ (-J)

lemma scale_error {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    tailConstant J * rexp (-(amplitude σ * n) / 8) =
      tailConstant J / σ^(125*n) := by
  rw [amplitude, neg_div, Real.exp_neg, div_eq_mul_inv]
  congr 2
  rw [show 1000 * Real.log σ * n * 8⁻¹ = ((↑(125*n : ℕ) : ℝ) * Real.log σ) by
    push_cast; ring, Real.exp_nat_mul, Real.exp_log hσ]

theorem window_small : Tendsto (fun σ => window σ / σ) atTop (𝓝 0) := by
  have hu : Tendsto (fun σ : ℝ => 16 * (√σ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (16:ℝ)
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with σ hσ
    unfold window
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with σ hσ
    have h := Real.sqrt_le_sqrt (show Real.log σ ≤ σ by linarith [Real.log_le_sub_one_of_pos hσ])
    unfold window
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h hσ.le).trans ?_) (by norm_num)
    rw [div_le_iff₀ hσ, ← Real.sq_sqrt hσ.le, sq, Real.sqrt_mul_self (Real.sqrt_nonneg _),
      inv_mul_cancel_left₀ (Real.sqrt_pos_of_pos hσ).ne']

structure PowerData (J lam K U : ℝ) (B : ℝ → ℝ) (D : ℂ → Samples) : Prop where
  pos : 0 < J
  bound : 0 ≤ K
  decay : ∀ᶠ z : ℂ in 𝓝 0, ∀ g m, ‖D z g m‖ ≤ K * ‖z‖ ^ 2 / (1 + |(g : ℝ)|)^2
  average : F (padicZ η J) J 0 = lam
  harmonics : ∀ k : ℤ, k ≠ 0 → F (padicZ η J) J k = 0
  envelope : ∀ ξ, B ξ ≠ 0
  correction : ∀ᶠ z : ℂ in 𝓝 0, ∀ ξ, Q η J U B z (D z) ξ = 0

variable {η} {lam K U σ : ℝ} {B : ℝ → ℝ} {D : ℂ → Samples}

structure LocalProfile (η : Measure Units₅) (J lam : ℝ) (D : ℂ → Samples) (z : ℂ) : Prop where
  size : ‖z‖ ≤ 1/4
  control : Control J (D z)
  profile : ∀ t : ℝ, 0 < t →
    weightedProfile η J z (D z) t = ↑(coefficient 5 J lam * t ^ (-J))

theorem PowerData.localProfile (h : PowerData η J lam K U B D) :
    ∀ᶠ z : ℂ in 𝓝 0, LocalProfile η J lam D z := by
  have ht : Tendsto (fun z : ℂ => step 5 J * (K * ‖z‖ ^ 2)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => step 5 J * (K * ‖z‖ ^ 2)) := by fun_prop
    simpa using hc.tendsto (0 : ℂ)
  have hr : 0 < min 1 (floorRate J / 4) :=
    lt_min one_pos (div_pos (floorRate_pos h.pos) (by norm_num))
  filter_upwards [h.decay, weighted_power_law_near_zero η h.pos h.bound h.decay
    h.average h.harmonics h.envelope h.correction, ht.eventually (gt_mem_nhds hr),
    Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/4)] with z hd hpow hs hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact ⟨hz.le, control_of_decay h.pos (mul_nonneg h.bound (sq_nonneg ‖z‖)) hs.le hd, hpow⟩

structure WindowData (η : Measure Units₅) (J lam : ℝ) (D : ℂ → Samples) (σ : ℝ) : Prop where
  large : 1 ≤ σ
  amp : 1 ≤ amplitude σ
  width : 0 ≤ window σ
  small : window σ ≤ σ
  localProfile : ∀ v : ℝ, |v| ≤ window σ / σ → LocalProfile η J lam D (↑(v / (2*π)) : ℂ)

theorem PowerData.windowData (h : PowerData η J lam K U B D) :
    ∀ᶠ σ in atTop, WindowData η J lam D σ := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp h.localProfile
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)), window_small.eventually (gt_mem_nhds (lt_min hr one_pos))]
    with σ hσ hlog hw
  change 1 ≤ Real.log σ at hlog
  change window σ / σ < min r 1 at hw
  obtain ⟨hw',hw''⟩ := lt_min_iff.mp hw
  refine ⟨hσ, by unfold amplitude; linarith, by unfold window; positivity,
    (div_le_one (by linarith : 0 < σ)).mp hw''.le, ?_⟩
  intro v hv
  apply hball
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (show 0 < 2*π by positivity)]
  exact lt_of_le_of_lt (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three]))
    (lt_of_le_of_lt hv hw')

variable {ν : ℝ → FiveResidue → ℝ} {φ : ℝ → ℝ}

def Source (η : Measure Units₅) (J σ : ℝ) (D : ℂ → Samples)
    (ν : ℝ → FiveResidue → ℝ) : Prop :=
  ∀ v : ℝ, |v| ≤ window σ / σ →
    Matches η J (amplitude σ) (D (↑(v/(2*π)) : ℂ)) (fun q => residueTransform ν q v)

theorem WindowData.symReturn_bound (w : WindowData η J lam D σ) (hJ : 0 < J)
    (hν : Source η J σ D ν) {n : ℕ} (hn : 0 < n) (v : ℝ) (hv : |v| ≤ window σ / σ) :
    ‖symReturn (residueTransform ν) n v - (mainD J lam σ n : ℂ)‖ ≤
      tailConstant J / σ^(125*n) := by
  have hs := w.localProfile v hv
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht := one_le_mul_of_one_le_of_one_le w.amp hn'
  have he := symReturn_error η hJ hs.size hs.control (hν v hv) ht
  rw [hs.profile _ (zero_lt_one.trans_le ht), scale_error (zero_lt_one.trans_le w.large)] at he
  exact he

open scoped ComplexConjugate

theorem residue_conj (hν : ResidueData ν) (q : ℤ) (v : ℝ) :
    residueTransform ν (-q) v = conj (residueTransform ν q v) := by
  simpa using hν.conj_neg (-q) v |>.symm

omit [IsProbabilityMeasure η] in
theorem WindowData.symReturn_summable (w : WindowData η J lam D σ) (hν : ResidueData ν)
    (n : ℕ) (v : ℝ) (hv : |v| ≤ window σ / σ) :
    Summable (fun q : ℤ => if q = 0 then (0:ℂ)
      else (residueTransform ν q v)^n * (symWeight q (v / (2*π)) : ℂ)) := by
  have hv' := hv.trans ((div_le_one (zero_lt_one.trans_le w.large)).mpr w.small)
  exact (symReturn_eq _ n v (by linarith) (fun q => hν.norm_le q v)
    (fun q => residue_conj hν q v)).1

theorem WindowData.integral (w : WindowData η J lam D σ) (hJ : 0 < J)
    (hν : Source η J σ D ν) (hdata : ResidueData ν) {n : ℕ} (hn : 0 < n)
    (hφ : CentralData φ) (hφle : ∀ v, |φ v| ≤ 1)
    (hφzero : ∀ v, window σ / σ < |v| → φ v = 0)
    (hi : Integrable (defect σ n (fun t => (φ t : ℂ)))) :
    Integrable (defect σ n (mainCells φ ν)) ∧
    (∫ t, defect σ n (mainCells φ ν) t) =
      σ * centralU σ φ n + (mainD J lam σ n * centralQ σ φ n +
        returnError σ φ (residueTransform ν) (mainD J lam σ) n) / (4*π^2*σ) ∧
    |returnError σ φ (residueTransform ν) (mainD J lam σ) n| ≤
      4 * π^2 * (2*tailConstant J) * window σ / σ^(125*n) := by
  exact return_integral_of_symReturn hn w.large w.width w.small (tailConstant_nonneg J)
    le_rfl φ (residueTransform ν) (mainCells φ ν) (mainD J lam σ) hφ.continuous hφle hφzero
    hdata.continuousTransform hdata.zero hdata.norm_le (residue_conj hdata)
    (mainCells_apply φ ν) hi (w.symReturn_bound hJ hν hn)

/-! ## A nonreal characteristic value -/

lemma sin_nonzero {x : ℝ} (hx : x ≠ 0) (hπ : |x| < π) : Real.sin x ≠ 0 := by
  rcases lt_or_gt_of_ne hx with h|h
  · have hh := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith [(abs_lt.mp hπ).1])
    rw [Real.sin_neg] at hh
    exact ne_of_lt (neg_pos.mp hh)
  exact (Real.sin_pos_of_pos_of_lt_pi h (abs_lt.mp hπ).2).ne'

theorem high_power_nonreal (hJ : 0 < J) (hA : 0 < A) {Z : ℂ} (hZ : Z.im ≠ 0) :
    ∀ᶠ g : ℕ in atTop, (cexp (-(A * (↑(rho 5 J ^ g) : ℂ) * Z))).im ≠ 0 := by
  have hh : Tendsto (fun g : ℕ => -(A * rho 5 J ^ g * Z.im)) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (rho_pos J).le
      (rho_lt hJ)).const_mul A).mul_const Z.im).neg
  filter_upwards [hh.eventually (Metric.ball_mem_nhds (0:ℝ) Real.pi_pos)] with g hg
  rw [dist_zero_right, Real.norm_eq_abs] at hg
  rw [Complex.exp_im, Complex.neg_im, ← Complex.ofReal_mul, Complex.mul_im,
    Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re]
  exact mul_ne_zero (Real.exp_pos _).ne' (sin_nonzero
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hA.ne' (pow_ne_zero _ (rho_pos J).ne')) hZ)) hg)

omit [IsProbabilityMeasure η] in
theorem PowerData.at_zero (h : PowerData η J lam K U B D) (g : ℤ) (m : Site) :
    adjustedRate η J (D 0) g m = padicZ η J m := by
  have hd : D 0 g m = 0 := by simpa using h.decay.self_of_nhds g m
  simp [adjustedRate, hd]

omit [IsProbabilityMeasure η] in
theorem WindowData.nonreal (w : WindowData η J lam D σ) (h : PowerData η J lam K U B D)
    (hν : Source η J σ D ν) (m : Site) (hm : (padicZ η J m).im ≠ 0) :
    ∀ᶠ g : ℕ in atTop, (residueTransform ν (5 ^ g * m.val) 0).im ≠ 0 := by
  have hv : |(0:ℝ)| ≤ window σ / σ := by
    rw [abs_zero]
    exact div_nonneg w.width (zero_le_one.trans w.large)
  filter_upwards [high_power_nonreal h.pos (zero_lt_one.trans_le w.amp) hm] with g hg
  have he := hν 0 hv g m
  dsimp only at he
  rw [he, zero_div, Complex.ofReal_zero, h.at_zero]
  exact hg

omit [IsProbabilityMeasure η] in
theorem WindowData.nonreal_grid (w : WindowData η J lam D σ) (h : PowerData η J lam K U B D)
    (hν : Source η J σ D ν) (hφ : CentralData φ) (hm : ∃ m, (padicZ η J m).im ≠ 0) :
    ∃ q : ℤ, (mainCells φ ν (2*π*q)).im ≠ 0 := by
  obtain ⟨m,hm⟩ := hm
  obtain ⟨g,hg⟩ := (w.nonreal h hν m hm).exists
  exact ⟨5^g * m.val, by rwa [mainCells_grid hφ]⟩

/-- Return estimate, absolute convergence, positivity of its leading coefficient,
and asymmetry on the residue group for all sufficiently large scales. -/
theorem PowerData.returns (h : PowerData η J lam K U B D)
    (hlam : 0 < lam) (hm : ∃ m, (padicZ η J m).im ≠ 0) :
    0 < coefficient 5 J lam ∧
    ∀ᶠ σ : ℝ in atTop, ∀ ν, ResidueData ν → Source η J σ D ν →
      (∃ q, (residueTransform ν q 0).im ≠ 0) ∧
      ∀ (n : ℕ), 0 < n → ∀ v : ℝ, |v| ≤ window σ / σ →
      Summable (fun q : ℤ => if q = 0 then (0:ℂ)
        else (residueTransform ν q v)^n * (symWeight q (v / (2*π)) : ℂ)) ∧
      ‖symReturn (residueTransform ν) n v - (mainD J lam σ n : ℂ)‖ ≤
        tailConstant J / σ^(125*n) := by
  refine ⟨coefficient_pos (by decide) h.pos hlam, ?_⟩
  obtain ⟨m,hm⟩ := hm
  filter_upwards [h.windowData] with σ w
  intro ν hdata hν
  obtain ⟨g,hg⟩ := (w.nonreal h hν m hm).exists
  exact ⟨⟨_, hg⟩, fun n hn v hv => ⟨w.symReturn_summable hdata n v hv,
    w.symReturn_bound h.pos hν hn v hv⟩⟩

#print axioms pin_bijective
#print axioms symmetric_reindex
#print axioms summable_tailNorm
#print axioms negative_tail_bound
#print axioms symReturn_error
#print axioms PowerData.windowData
#print axioms WindowData.symReturn_bound
#print axioms WindowData.integral
#print axioms WindowData.nonreal_grid
#print axioms PowerData.returns
end ReturnBridge
