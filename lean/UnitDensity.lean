import UnitHaar

/-! # Realization by a density on the 5-adic units -/
open Set Real Complex Filter MeasureTheory Metric
open UnitHaar ReturnBridge
open PoissonLaw hiding contribution law
open AtomicMellin (Units₅ Sites padicZ rho step step_pos reflect representative uniformValue)
open scoped AtomicMellin Topology ComplexConjugate ENNReal
noncomputable section
namespace UnitDensity
abbrev Layer := Units₅ → ℂ

def density (f : ℕ → Layer) (u : Units₅) : ℂ := 1 + ∑' n, f n u

def law (f : ℕ → Layer) : Measure Units₅ :=
  omega.withDensity (fun u => ENNReal.ofReal (density f u).re)

/-- A layer contributes zero mass. A summable envelope yields uniform convergence.
A separate lower envelope allows the positive first three Riesz products to be large. -/
structure Valid (f : ℕ → Layer) : Prop where
  continuous : ∀ n, Continuous (f n)
  real : ∀ n u, conj (f n u) = f n u
  mean : ∀ n, ∫ u, f n u ∂omega = 0
  majorant : ∃ M : ℕ → ℝ, Summable M ∧ ∀ n u, ‖f n u‖ ≤ M n
  deficit : ∃ M : ℕ → ℝ, Summable M ∧ (∑' n, M n) ≤ 3/4 ∧ ∀ n u, -M n ≤ (f n u).re


variable {J : ℝ} {f : ℕ → Layer} {g : Layer}

lemma integrable (hg : Continuous g) : Integrable g omega :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma summable_integral {M : ℕ → ℝ} (hM : Summable M) (hc : ∀ n, Continuous (f n))
    (hb : ∀ n u, ‖f n u‖ ≤ M n) :
    Summable (fun n => ∫ u, ‖f n u‖ ∂omega) := by
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_ hM
  intro n
  simpa using integral_mono (integrable (hc n)).norm (integrable_const (M n)) (hb n)

namespace Valid
variable (h : Valid f)
include h

lemma density_continuous : Continuous (density f) := by
  obtain ⟨M,hM,hb⟩ := h.majorant
  exact continuous_const.add (continuous_tsum h.continuous hM hb)

lemma density_real (u : Units₅) : ((density f u).re : ℂ) = density f u := by
  have he : conj (density f u) = density f u := by
    rw [density,map_add,map_one,Complex.conj_tsum]
    simp_rw [h.real]
  obtain ⟨a,ha⟩ := Complex.conj_eq_iff_real.mp he
  rw [ha, Complex.ofReal_re]

lemma density_lower (u : Units₅) : 1/4 ≤ (density f u).re := by
  obtain ⟨M,hM,hb⟩ := h.majorant
  obtain ⟨T,hT,ht,hl⟩ := h.deficit
  have hs := hM.of_norm_bounded (fun n => hb n u)
  have hs' : Summable (fun n => (f n u).re) :=
    hM.of_norm_bounded (fun n => by rw [Real.norm_eq_abs]; exact
      (Complex.abs_re_le_norm _).trans (hb n u))
  have hu := hT.neg.tsum_le_tsum (fun n => hl n u) hs'
  rw [tsum_neg] at hu
  rw [density,Complex.add_re,Complex.one_re,Complex.re_tsum hs]
  linarith

theorem density_mean : (∫ u, density f u ∂omega) = 1 := by
  obtain ⟨M,hM,hb⟩ := h.majorant
  have hc := continuous_tsum h.continuous hM hb
  unfold density
  rw [integral_add (integrable_const _) (integrable hc),
    ← integral_tsum_of_summable_integral_norm (fun i => integrable (h.continuous i))
      (summable_integral hM h.continuous hb)]
  simp [h.mean]

lemma density_int : Integrable (fun u => (density f u).re) omega :=
  (Complex.continuous_re.comp h.density_continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma law_apply (s : Set Units₅) (hs : MeasurableSet s) :
    law f s = ENNReal.ofReal (∫ u in s, (density f u).re ∂omega) := by
  rw [law, withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal h.density_int.integrableOn
    (Eventually.of_forall fun u => (by norm_num : (0:ℝ) ≤ 1/4).trans (h.density_lower u))).symm

theorem probability : IsProbabilityMeasure (law f) := by
  rw [isProbabilityMeasure_iff, h.law_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have he : (∫ u, (density f u).re ∂omega) = (∫ u, density f u ∂omega).re :=
    integral_re (integrable h.density_continuous)
  rw [he,h.density_mean,Complex.one_re,ENNReal.ofReal_one]

theorem cylinders : ∃ hi : ℝ, CylinderBounds (law f) ((1/4)*(5/4)) hi := by
  obtain ⟨A,hA⟩ := (isCompact_univ.image (Complex.continuous_re.comp h.density_continuous)).bddAbove
  have hu (u : Units₅) : (density f u).re ≤ A := hA (mem_image_of_mem _ (mem_univ u))
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4)
    ((h.density_lower 1).trans (hu 1))
  refine ⟨A*(5/4), cylinderBounds_of_comparison (by norm_num) hpos cylinder ?_⟩
  intro s hs
  rw [measureReal_def (law f), h.law_apply s hs,
    ENNReal.toReal_ofReal (integral_nonneg (fun u => (by norm_num : (0:ℝ) ≤ 1/4).trans
      (h.density_lower u)))]
  constructor
  · simpa only [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on
      (integrable_const (1/4:ℝ)).integrableOn h.density_int.integrableOn hs
        (fun u _ => h.density_lower u)
  · simpa only [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on
      h.density_int.integrableOn (integrable_const A).integrableOn hs (fun u _ => hu u)

theorem integral_law (g : Layer) : (∫ u, g u ∂law f) = ∫ u, g u * density f u ∂omega := by
  have hm : Measurable (fun u => ENNReal.ofReal (density f u).re) :=
    (Complex.continuous_re.comp h.density_continuous).measurable.ennreal_ofReal
  rw [law, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal ((by norm_num : (0:ℝ) ≤ 1/4).trans (h.density_lower u))]
  refine Complex.real_smul.trans ?_
  rw [h.density_real, mul_comm]

theorem rate (J : ℝ) (m : Sites 5) :
    padicZ (law f) J m = increment J m (density f) := by
  rw [AtomicMellin.padicZ_eq_rate, AtomicMellin.rate, increment]
  refine tsum_congr fun n => ?_
  rw [AtomicMellin.rateLevel, contribution, h.integral_law]
  simp_rw [char,character_site]

end Valid
/-! ## Linearity of the rate in the density -/

lemma weighted_continuous (m : Sites 5) (n : ℕ) (hg : Continuous g) :
    Continuous (fun u => (1 - char n m.val u) * g u) :=
  (continuous_const.sub (char_continuous _ _)).mul hg

lemma weighted_norm (m : Sites 5) (n : ℕ) {M : ℝ} (hg : ∀ u, ‖g u‖ ≤ M)
    (u : Units₅) : ‖(1 - char n m.val u) * g u‖ ≤ 2*M := by
  rw [norm_mul]
  exact mul_le_mul ((norm_sub_le _ _).trans_eq (by rw [norm_one,char_norm,one_add_one_eq_two]))
    (hg u) (norm_nonneg _) (by norm_num)

lemma contribution_bound (J : ℝ) (m : Sites 5) (n : ℕ) {M : ℝ} (hg : ∀ u, ‖g u‖ ≤ M) :
    ‖contribution J m g n‖ ≤ rho 5 J ^ n * (2*M) := by
  rw [contribution,norm_mul,Complex.norm_of_nonneg (pow_nonneg (rho_pos J).le _)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (rho_pos J).le _)
  simpa using norm_integral_le_of_norm_le_const (μ := omega)
    (Eventually.of_forall (weighted_norm m n hg))

lemma contribution_summable (hJ : 0 < J) (m : Sites 5) (hg : Continuous g) :
    Summable (contribution J m g) := by
  obtain ⟨M,hM⟩ := (isCompact_univ.image hg.norm).bddAbove
  have hb : ∀ u, ‖g u‖ ≤ M := fun u => hM (mem_image_of_mem _ (mem_univ u))
  exact ((summable_geometric_of_lt_one (rho_pos J).le (rho_lt hJ)).mul_right (2*M)).of_norm_bounded
    (fun n => contribution_bound J m n hb)

theorem increment_add (hJ : 0 < J) (m : Sites 5) {g₁ g₂ : Layer}
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    increment J m (fun u => g₁ u + g₂ u) = increment J m g₁ + increment J m g₂ := by
  rw [increment, increment, increment,
    ← (contribution_summable hJ m h₁).tsum_add (contribution_summable hJ m h₂)]
  refine tsum_congr fun n => ?_
  simp_rw [contribution, mul_add]
  rw [integral_add (integrable (weighted_continuous m n h₁))
    (integrable (weighted_continuous m n h₂)), mul_add]

theorem increment_const_mul (J : ℝ) (m : Sites 5) (a : ℂ) (g : Layer) :
    increment J m (fun u => a * g u) = a * increment J m g := by
  rw [increment,increment,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [contribution,contribution]
  simp_rw [mul_left_comm (1 - char n m.val _) a]
  erw [integral_const_mul a (fun u => (1 - char n m.val u) * g u),mul_left_comm]
  rfl

theorem increment_sum {ι : Type*} (hJ : 0 < J) (m : Sites 5) (s : Finset ι)
    {F : ι → Layer} (hc : ∀ i, Continuous (F i)) :
    increment J m (fun u => ∑ i ∈ s, F i u) = ∑ i ∈ s, increment J m (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [increment,contribution]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [increment_add hJ m (hc i) (continuous_finset_sum _ (fun j _ => hc j)), ih]

theorem increment_tsum (hJ : 0 < J) (m : Sites 5)
    (hc : ∀ ℓ, Continuous (f ℓ)) {M : ℕ → ℝ} (hM : Summable M)
    (hb : ∀ ℓ u, ‖f ℓ u‖ ≤ M ℓ) :
    increment J m (fun u => ∑' ℓ, f ℓ u) = ∑' ℓ, increment J m (f ℓ) := by
  have hs := ((summable_geometric_of_lt_one (rho_pos J).le (rho_lt hJ)).mul_of_nonneg
    (hM.mul_left 2) (fun n => pow_nonneg (rho_pos J).le n)
    (fun i => mul_nonneg (by norm_num) ((norm_nonneg _).trans (hb i 1))))
  have hu : Summable (Function.uncurry (fun n ℓ => contribution J m (f ℓ) n)) :=
    hs.of_norm_bounded (fun k => contribution_bound J m k.1 (hb k.2))
  unfold increment
  rw [hu.tsum_comm]
  refine tsum_congr fun n => ?_
  have hi := fun i => weighted_continuous m n (hc i)
  have hj := summable_integral (hM.mul_left 2) hi (fun i => weighted_norm m n (hb i))
  unfold contribution
  simp_rw [← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm (fun i => integrable (hi i)) hj, tsum_mul_left]

/-- The actual Z value is the uniform value plus the increments of all layers. -/
theorem Valid.rate_series (h : Valid f) (hJ : 0 < J) (m : Sites 5) :
    padicZ (law f) J m = (uniformValue 5 J : ℂ) + ∑' ℓ, increment J m (f ℓ) := by
  obtain ⟨M,hM,hb⟩ := h.majorant
  rw [h.rate, show density f = fun u => 1 + ∑' ℓ, f ℓ u from rfl,
    increment_add hJ m continuous_const (continuous_tsum h.continuous hM hb),
    base_increment J hJ, increment_tsum hJ m h.continuous hM hb]


/-! ## Continuity in arbitrary perturbation parameters -/

open ContinuousMellin (baseRate floorRate floorRate_pos baseRate_lower baseRate_norm)

variable {X : Type*} [TopologicalSpace X] {η : X → Measure Units₅}

def rateDomain (J : ℝ) : Set ℂ :=
  closedBall 0 2 ∩ {z : ℂ | 2 * floorRate J ≤ z.re}

lemma compact_rateDomain (J : ℝ) : IsCompact (rateDomain J) :=
  (isCompact_closedBall (0:ℂ) 2).inter_right
    (isClosed_le continuous_const Complex.continuous_re)

lemma rateDomain_slit (hJ : 0 < J) {z : ℂ} (hz : z ∈ rateDomain J) : z ∈ slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl
    ((mul_pos (by norm_num) (floorRate_pos hJ)).trans_le hz.2))

lemma rateDomain_mem (μ : Measure Units₅) [IsProbabilityMeasure μ] (hJ : 0 < J) (m : Sites 5) :
    baseRate μ J m ∈ rateDomain J := by
  exact ⟨by rw [mem_closedBall, dist_zero_right]; exact baseRate_norm μ hJ m,
    baseRate_lower μ hJ m⟩

def phaseAt (J : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  cexp ((-↑(2 * Real.log (↑(5:ℤ):ℝ)) + 2 * π * I * k) *
    ((↑(step 5 J) : ℂ)⁻¹ * Complex.log z))

lemma phase_continuous (hJ : 0 < J) (k : ℤ) :
    ContinuousOn (phaseAt J k) (rateDomain J) := by
  intro z hz
  exact (continuousAt_const.mul (continuousAt_const.mul
    (continuousAt_clog (rateDomain_slit hJ hz)))).cexp.continuousWithinAt

theorem continuous_displacement (hJ : 0 < J) (hμ : ∀ x, IsProbabilityMeasure (η x))
    (hc : ∀ m, Continuous (fun x => padicZ (η x) J m)) (m : Sites 5) :
    Continuous (fun x => AtomicMellin.displacement (padicZ (η x) J) J m) := by
  have hh : Continuous (fun x => baseRate (η x) J m) := (hc m).div_const _
  exact continuous_const.mul (hh.clog (fun x => by
    letI := hμ x
    exact rateDomain_slit hJ (rateDomain_mem (η x) hJ m)))

/-- Pointwise continuity of the rates suffices for every harmonic. No uniform
continuity estimate in m is needed because the compact range controls the phase. -/
theorem continuous_F (hJ : 0 < J) (hμ : ∀ x, IsProbabilityMeasure (η x))
    (hc : ∀ m, Continuous (fun x => padicZ (η x) J m)) (k : ℤ) :
    Continuous (fun x => AtomicMellin.F (padicZ (η x) J) J k) := by
  obtain ⟨C,hC⟩ := (compact_rateDomain J).bddAbove_image (phase_continuous hJ k).norm
  have hm (m : Sites 5) : MapsTo (fun x => baseRate (η x) J m) univ (rateDomain J) := by
    intro x _
    letI := hμ x
    exact rateDomain_mem (η x) hJ m
  refine continuous_tsum
    (f := fun m x => AtomicMellin.siteWeight m * phaseAt J k (baseRate (η x) J m))
    ?_ ((AtomicMellin.summable_siteWeight 5).mul_right C) ?_
  · intro m
    have he : Continuous (fun x => baseRate (η x) J m) := (hc m).div_const _
    exact continuous_const.mul ((phase_continuous hJ k).comp_continuous he
      (fun x => hm m (mem_univ x)))
  intro m x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ (hm m (mem_univ x)))) (norm_nonneg _)

/-- When each integer sees only finitely many layers, continuity follows directly
from continuity of their individual increments. -/
theorem finite_dependence (hJ : 0 < J) {F : X → ℕ → Layer} (hv : ∀ x, Valid (F x))
    (hc : ∀ m n, Continuous (fun x => increment J m (F x n)))
    (hs : ∀ m, ∃ L, ∀ x n, L ≤ n → increment J m (F x n) = 0)
    (m : Sites 5) : Continuous (fun x => padicZ (law (F x)) J m) := by
  obtain ⟨L,hL⟩ := hs m
  have he (x : X) : padicZ (law (F x)) J m =
      (uniformValue 5 J : ℂ) + ∑ n ∈ Finset.range L, increment J m (F x n) := by
    rw [(hv x).rate_series hJ]
    exact congrArg _ (tsum_eq_sum (fun n hn => hL x n (by simpa using hn)))
  simp_rw [he]
  exact continuous_const.add (continuous_finset_sum _ (fun i _ => hc m i))

#print axioms Valid.density_lower
#print axioms Valid.probability
#print axioms Valid.cylinders
#print axioms Valid.rate_series
#print axioms continuous_displacement
#print axioms continuous_F
#print axioms finite_dependence
end UnitDensity
