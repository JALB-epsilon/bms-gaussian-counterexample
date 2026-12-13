import CentralVolterra
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Analytic inversion of the central radius

With p = 2(J + 1) a natural number, put B(z) = z H(z)^p.
The derivative of B at zero is one. Its analytic inverse b gives
D = 1 / (H ∘ b)^2 and hence D(B(z)) H(z)^2 = 1 near zero.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section

namespace AbsoluteMoment.Atomic.Central


variable {J R : ℝ} {p : ℕ} {D : ℝ → ℝ}

/-- Analytic data on a fixed interval of parameters independent of σ. -/
structure Branch (J : ℝ) (p : ℕ) (D : ℝ → ℝ) (R : ℝ) : Prop where
  Jge : 1 ≤ J
  pos : 0 < R
  origin : D 0 = 1
  tangent : HasDerivAt D (2*moments J 0) 0
  analytic : ∀ z ∈ Icc 0 R, AnalyticAt ℝ D z
  mono : MonotoneOn D (Icc 0 R)
  bound : ∀ z ∈ Icc 0 R, D z ≤ 2
  Hbound : ∀ z ∈ Icc 0 R, 1/2 ≤ H J z ∧ H J z ≤ 1
  small : ∀ z ∈ Icc 0 R, 4*moments J 0*|z| < 1
  inverse : ∀ z ∈ Icc 0 R, D (z * H J z ^ p) * H J z ^ 2 = 1

lemma Branch.one_le (h : Branch J p D R) {z : ℝ} (hz : z ∈ Icc 0 R) : 1 ≤ D z :=
  h.origin.symm.trans_le (h.mono ⟨le_rfl,h.pos.le⟩ hz hz.1)

private lemma inverse_exists (hJ : 1 ≤ J) (p : ℕ) :
    ∃ D : ℝ → ℝ, D 0 = 1 ∧ HasDerivAt D (2*moments J 0) 0 ∧
      AnalyticAt ℝ D 0 ∧ ∀ᶠ z in 𝓝 0, D (z * H J z ^ p) * H J z ^ 2 = 1 := by
  let B : ℝ → ℝ := fun z => z * H J z ^ p
  have hB : AnalyticAt ℝ B 0 := analyticAt_id.mul ((H_analytic hJ).pow p)
  have hB0 : B 0 = 0 := by simp [B]
  have hB' : deriv B 0 = 1 := by
    have hder : HasDerivAt B 1 0 := by
      simpa [B] using (hasDerivAt_id' (0:ℝ)).mul ((H_deriv hJ).pow p)
    exact hder.deriv
  have hne : deriv B 0 ≠ 0 := by simp [hB']
  let b := hB.hasStrictDerivAt.localInverse _ _ _ hne
  have hb : AnalyticAt ℝ b 0 := by
    simpa only [hB0] using hB.analyticAt_localInverse hne
  have hb' : HasDerivAt b 1 0 := by
    simpa only [hB0, hB', inv_one] using (hB.hasStrictDerivAt.to_localInverse hne).hasDerivAt
  have hleft : ∀ᶠ z in 𝓝 0, b (B z) = z := hB.hasStrictDerivAt.eventually_left_inverse hne
  have hb0 : b 0 = 0 := by simpa only [hB0] using hleft.self_of_nhds
  have hHa : AnalyticAt ℝ (H J) (b 0) := hb0.symm ▸ H_analytic hJ
  have hHd : HasDerivAt (H J) (-moments J 0) (b 0) := hb0.symm ▸ H_deriv hJ
  have hn : ((H J ∘ b)^2) (0:ℝ) ≠ 0 := by simp [hb0]
  refine ⟨((H J ∘ b)^2)⁻¹, by simp [hb0], ?_, ((hHa.comp hb).pow 2).inv hn, ?_⟩
  · simpa [hb0] using (((hHd.comp 0 hb').pow 2).inv hn)
  · have hp : ∀ᶠ z in 𝓝 0, 0 < H J z :=
      (H_analytic hJ).continuousAt.eventually (lt_mem_nhds (by simp))
    filter_upwards [hleft, hp] with z hz hz'
    change (H J (b (B z)) ^ 2)⁻¹ * H J z ^ 2 = 1
    rw [hz, inv_mul_cancel₀ (pow_ne_zero _ hz'.ne')]

/-- Choose a single real analytic branch and a parameter interval independent of
the observation and the subsequent scale. -/
theorem exists_branch (hJ : 1 ≤ J) (p : ℕ) : ∃ D R, Branch J p D R := by
  obtain ⟨D,hD0,hDd,hDa,hI⟩ := inverse_exists hJ p
  have hHa := H_analytic hJ
  have hd : 0 < deriv D 0 := hDd.deriv.symm ▸ mul_pos zero_lt_two (moments_pos hJ 0)
  have hh : deriv (H J) 0 < 0 := by
    rw [(H_deriv hJ).deriv]
    exact neg_neg_of_pos (moments_pos hJ 0)
  have he : ∀ᶠ z in 𝓝 (0:ℝ), AnalyticAt ℝ D z ∧ AnalyticAt ℝ (H J) z ∧
      0 < deriv D z ∧ deriv (H J) z < 0 ∧ D z < 2 ∧ 1/2 < H J z ∧
      4*moments J 0*|z| < 1 ∧ D (z * H J z ^ p) * H J z ^ 2 = 1 := by
    have hs : ContinuousAt (fun z : ℝ => 4*moments J 0*|z|) 0 := by fun_prop
    exact hDa.eventually_analyticAt.and (hHa.eventually_analyticAt.and
      ((hDa.deriv.continuousAt.eventually (lt_mem_nhds hd)).and
      ((hHa.deriv.continuousAt.eventually (gt_mem_nhds hh)).and
      ((hDa.continuousAt.eventually (gt_mem_nhds (by simp [hD0]))).and
      ((hHa.continuousAt.eventually (lt_mem_nhds (by simp; norm_num))).and
      ((hs.eventually (gt_mem_nhds (by simp))).and hI))))))
  obtain ⟨ε,hε,hne⟩ := Metric.eventually_nhds_iff.mp he
  have hR : 0 < ε/2 := half_pos hε
  have hr {z : ℝ} (hz : z ∈ Icc 0 (ε/2)) :=
    hne (y := z) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.1]; linarith [hz.2])
  have hmono := strictMonoOn_of_deriv_pos (f := D) (convex_Icc 0 (ε/2))
    (fun _ hz => (hr hz).1.continuousAt.continuousWithinAt)
    (fun _ hz => (hr (interior_subset hz)).2.2.1)
  have hanti := strictAntiOn_of_deriv_neg (f := H J) (convex_Icc 0 (ε/2))
    (fun _ hz => (hr hz).2.1.continuousAt.continuousWithinAt)
    (fun _ hz => (hr (interior_subset hz)).2.2.2.1)
  refine ⟨D,ε/2,hJ,hR,hD0,hDd,fun _ hz => (hr hz).1,hmono.monotoneOn,
    fun _ hz => (hr hz).2.2.2.2.1.le,?_,fun _ hz => (hr hz).2.2.2.2.2.2.1,
    fun _ hz => (hr hz).2.2.2.2.2.2.2⟩
  exact fun _ hz => ⟨(hr hz).2.2.2.2.2.1.le,
    (hanti.antitoneOn ⟨le_rfl,hR.le⟩ hz hz.1).trans_eq (H_zero _)⟩

end AbsoluteMoment.Atomic.Central

