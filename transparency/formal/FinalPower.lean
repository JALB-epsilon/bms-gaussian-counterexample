import CircleAssembly
import NineConcrete
/-!
# A direct check of the power law and the return multiplier

This module imports the harmonic estimates directly. It assembles the power law for a
real exponent J, keeping the density, the absolute convergence of both
series and the regularity of the rates at all signed scales visible.
The two solvers act on the same measure. No assumption on J beyond a
single lower threshold enters the conclusion.

After building CircleAssembly and NineConcrete, run lake env lean on this file.
-/

open Filter MeasureTheory Metric
open AbsoluteMoment.Atomic AbsoluteMoment.Atomic.Construction IntegerBands SectionNine
open SectionFive (Scale)
open SectionEight
open AtomicMellin (Units₅ padicZ coefficient)
open ContinuousMellin (Site Samples adjustedRate weightedTerm weightedProfile)
open scoped AtomicMellin Topology
namespace BridgeAudit
noncomputable section

/-- The correction and every displaced rate have one common disk.
The raw coefficient fields specify holomorphy, evenness, reality on
the real axis, zero mass, the conductor bound and the Fourier identity. -/
def PowerLaw (η : Measure Units₅) (J : ℝ) : Prop :=
  ∃ (D : ℂ → Samples) (β : ℂ → FiveResidue → ℂ) (r C c : ℝ),
    0 < r ∧ 0 < c ∧ BetaBridge.Raw η J D β r C ∧
    (∀ (g : ℤ) m, DifferentiableOn ℂ (fun z => adjustedRate η J (D z) g m) (ball 0 r)) ∧
    (∀ (g : ℤ) m, adjustedRate η J (D 0) g m = padicZ η J m) ∧
    ∀ z ∈ ball (0:ℂ) r,
      Summable (fun x => ‖β z x‖) ∧
      (∀ (g : ℤ) m, adjustedRate η J (D (-z)) g m = adjustedRate η J (D z) g m ∧
        1/4 < (adjustedRate η J (D z) g m).re) ∧
      ∀ t : ℝ, 0 < t →
        Summable (fun i => ‖weightedTerm η J z (D z) t i‖) ∧
        weightedProfile η J z (D z) t = ↑(c * t ^ (-J))

/-- Restrict the coefficient family to a smaller disk without changing it. -/
private theorem restrict_raw {η : Measure Units₅} {J r b C : ℝ} {D : ℂ → Samples}
    {β : ℂ → FiveResidue → ℂ} (h : BetaBridge.Raw η J D β b C) (hr : 0 < r) (hle : r ≤ b) :
    BetaBridge.Raw η J D β r C := by
  have hsub : ball (0:ℂ) r ⊆ ball 0 b := ball_subset_ball hle
  exact ⟨hr,h.constant,fun x => (h.diff x).mono hsub,
    fun z hz => h.bound z (hsub hz),fun z hz => h.real z (hsub hz),
    fun z hz => h.even z (hsub hz),fun z hz => h.zero z (hsub hz),
    fun z hz => h.formula z (hsub hz)⟩

/-- Solve the real equation on the selected measure and use that very
solution in both the power law and the coefficient expansion. -/
theorem line {η : Measure Units₅} {J l U lo hi : ℝ} {B : ℝ → ℝ}
    (A : LineBounds J U B η) (hl : 0 < l) (hc : PoissonLaw.CylinderBounds η lo hi)
    (h0 : AtomicMellin.F (padicZ η J) J 0 = l)
    (hk : ∀ k : ℤ, k ≠ 0 → AtomicMellin.F (padicZ η J) J k = 0) : PowerLaw η J := by
  obtain ⟨S,r,R,P,hη,hJ,_,_,hS⟩ := A
  rw [← hη, ← hJ] at h0 hk ⊢
  rw [← hη] at hc
  obtain ⟨u,hu⟩ := hS.solve
  have hd := S.scheme.lift_holo isOpen_ball S.bands hu.bound hu.analytic
  have h2 := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hS.nonneg
  have hs := S.estimates.samplesOn hS.disk h2 hu.small hd hu.even hu.real
  let D := fun z => S.scheme.lift (u z)
  have hp : ReturnBridge.PowerData S.η S.J l (S.L*(2*P)) S.U S.B D := by
    refine ⟨S.pos,mul_nonneg S.estimates.nonneg h2,?_,h0,hk,S.nz,?_⟩
    · filter_upwards [ball_mem_nhds (0:ℂ) hS.disk] with z hz
      intro g m
      apply (S.estimates.global (hu.small z hz) g m).trans
      simp only [mul_assoc,le_refl]
    · filter_upwards [ball_mem_nhds (0:ℂ) hS.disk] with z hz
      exact hu.solves z hz
  obtain ⟨b,hb⟩ := hs.raw S.pos hc
  obtain ⟨a,ha,he⟩ := Metric.mem_nhds_iff.mp hp.localProfile
  let w := min a (min b r)
  have hw : 0 < w := lt_min ha (lt_min hb.radius hS.disk)
  have hwr : w ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hwb : w ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hwa : w ≤ a := min_le_left _ _
  have hraw := restrict_raw hb hw hwb
  refine ⟨D,_,w,_,coefficient 5 S.J l,hw,
    AtomicMellin.coefficient_pos (by decide) S.pos hl,hraw,?_,?_,?_⟩
  · intro g m
    exact (((hd g m).const_mul _).cexp.const_mul _).mono (ball_subset_ball hwr)
  · intro g m
    have hdz : D 0 g m = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      simpa using S.estimates.global (hu.small 0 (mem_ball_self hS.disk)) g m
    simp [adjustedRate,hdz]
  intro z hz
  have hq : ReturnBridge.LocalProfile S.η S.J l D z := he (ball_subset_ball hwa hz)
  refine ⟨?_,?_,?_⟩
  · exact Summable.of_nonneg_of_le (fun x => norm_nonneg _) (hraw.bound z hz)
      ((hc.summable_P S.pos).mul_left _)
  · intro g m
    exact ⟨by simp only [D,hu.even _ (ball_subset_ball hwr hz)],
      ContinuousMellin.adjustedRate_lower S.η S.pos hq.control g m⟩
  · intro t ht
    exact ⟨ContinuousMellin.weighted_summable S.η S.pos hq.size hq.control ht,hq.profile t ht⟩

/-- The signed grid and the signs are chosen before the real exponent J. -/
theorem independent_power : ∀ᶠ J : ℝ in atTop, ∃ f : ℕ → UnitDensity.Layer,
    IsProbabilityMeasure (UnitDensity.law f) ∧ Continuous (UnitDensity.density f) ∧
    (∀ x, ((UnitDensity.density f x).re : ℂ) = UnitDensity.density f x) ∧
    (∀ x, 1/4 ≤ (UnitDensity.density f x).re) ∧
    (∃ m, (padicZ (UnitDensity.law f) J m).im ≠ 0) ∧ PowerLaw (UnitDensity.law f) J := by
  obtain ⟨Nd,hNd⟩ := exists_nat_ge deltaConstant
  obtain ⟨Nr,hr⟩ := Scale.eventually_ready
  obtain ⟨Nv,hv⟩ := Scale.eventually_largeDensity
  obtain ⟨Ne,he⟩ := integer_band_estimates
  obtain ⟨Nl,hl⟩ := SectionNine.eventually_concrete deltaConstant deltaConstant_pos.le
  obtain ⟨S,hS⟩ := SectionFive.arbitrarily_large (Nd + Nr + Nv + Ne + Nl)
  obtain ⟨s,hs⟩ := S.balanced
  have hN : deltaConstant ≤ S.N := hNd.trans (Nat.cast_le.mpr (by omega))
  filter_upwards [eventually_ge_atTop ((S.N:ℝ)^200)] with J hj
  let R := 1/(S.N:ℝ)^20
  have hR : 0 < R := by have := S.real_pos; unfold R; positivity
  let η := fun u => S.eta s J (displacement S u)
  have hd (u : Seq) (hu : u ∈ admissible partition R) :
      S.DensityInputs J (displacement S u) :=
    ⟨hr S (by omega),hv S (by omega),hj,
       admissible_of_small deltaConstant_pos.le hN (displacement_small S hu)⟩
  have hc : ∀ m, ContinuousOn (fun u => padicZ (η u) J m) (admissible partition R) := by
    intro m
    rw [continuousOn_iff_continuous_restrict]
    exact Scale.eta_continuous (δ := fun x : admissible partition R => displacement S x)
      hs (S.J_pos hj) (fun x => hd _ x.property)
      (fun ℓ i => (displacement_cont S ℓ i).comp continuous_subtype_val) m
  obtain ⟨u,hu,hlam,h0,hk⟩ := solve_discrete partition_bands hR (S.J_pos hj)
    S.envelope_even S.envelope_pos (U := S.U) (η := η)
    (fun x hx => (hd x hx).probability hs) hc
    (fun x hx => he S (by omega) hx (hd x hx) hs (displacement_small S hx))
  have hu' := hd u hu
  have hvalid := hu'.valid hs
  obtain ⟨hi,hcy⟩ := hvalid.cylinders
  exact ⟨S.layerArray s J (displacement S u), hvalid.probability,hvalid.density_continuous,
    hvalid.density_real,hvalid.density_lower,⟨_,hu'.nonreal hs 0 0⟩,
    line (hl S (by omega) hu' hs (displacement_small S hu)) hlam hcy h0 hk⟩

/-- Evenness of the multiplier follows from the ratio on its whole window. -/
theorem multiplier_even {j : ℕ} {c C₀ C₁ σ : ℝ} {ν M}
    (hσ : 1 < σ) (h : ReturnEstimates j c C₀ C₁ σ ν M) (u : FiveResidue)
    (w : ℝ) (hw : |w| ≤ ReturnBridge.window σ) : M u (-w) = M u w := by
  by_cases h0 : w = 0
  · simp [h0]
  have h' := h.ratio u (-w) (by rwa [abs_neg])
  rw [neg_div,h.data.even,neg_sq,h.ratio u w hw] at h'
  have hp : 0 < small j σ := by
    unfold small ReturnBridge.amplitude
    have := Real.log_pos hσ
    positivity
  exact mul_left_cancel₀ (mul_ne_zero hp.ne' (pow_ne_zero _ h0)) (add_left_cancel h'.symm)

#print axioms independent_power
#print axioms multiplier_even
end
end BridgeAudit
