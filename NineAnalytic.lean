import NinePicard
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Holomorphic dependence of inverse-transform samples

Cauchy's estimate supplies one integrable majorant for the derivatives
on a smaller disk. This only requires a uniform bound for the original
integrand, with pointwise holomorphy in the parameter.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open Metric

theorem differentiable_integral {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℂ → ℝ → ℂ} {b : ℝ → ℝ}
    (hc : ∀ z ∈ Ω, Continuous (F z)) (hd : ∀ x, DifferentiableOn ℂ (fun z => F z x) Ω)
    (hb : Integrable b) (h : ∀ z ∈ Ω, ∀ x, ‖F z x‖ ≤ b x) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x) Ω := by
  classical
  intro z hz
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
  have hr' : 0 < r/2 := by positivity
  have hsub (w : ℂ) (hw : w ∈ ball z (r/2)) : closedBall w (r/2) ⊆ Ω :=
    (closedBall_subset_closedBall' (by linarith [mem_ball.mp hw] : r/2 + dist w z ≤ r)).trans hs
  have hw (w : ℂ) (hw : w ∈ ball z (r/2)) : w ∈ Ω :=
    hsub w hw (mem_closedBall_self hr'.le)
  let G (w : ℂ) (x : ℝ) := deriv (fun v => F v x) w
  have hm : AEStronglyMeasurable (G z) volume := by
    let H (v : ℂ) (x : ℝ) := if v ∈ Ω then slope (fun w => F w x) z v else 0
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f:=H)
    · intro v
      by_cases hv : v ∈ Ω
      · simp only [H,if_pos hv,slope_def_field]
        exact ((hc v hv).sub (hc z hz) |>.div_const _).aestronglyMeasurable
      · simp only [H,if_neg hv]
        exact aestronglyMeasurable_const
    · filter_upwards with x
      have ht := hasDerivAt_iff_tendsto_slope.mp
        ((hd x).differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
      apply ht.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hz)] with v hv
      simp [H,hv]
  have hi : Integrable (F z) := hb.mono' (hc z hz).aestronglyMeasurable
    (Eventually.of_forall (h z hz))
  have hu : ∀ᵐ x : ℝ, ∀ w ∈ ball z (r/2), ‖G w x‖ ≤ b x / (r/2) := by
    filter_upwards with x
    intro w hwt
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr'
      ((hd x).diffContOnCl_ball (hsub w hwt))
      (fun v hv => h v (hsub w hwt (sphere_subset_closedBall hv)) x)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds _ hr')
    ?_ hi hm hu (hb.div_const _) ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards [hΩ.mem_nhds hz] with w hwt
    exact (hc w hwt).aestronglyMeasurable
  · filter_upwards with x
    intro w hwt
    exact ((hd x).differentiableAt (hΩ.mem_nhds (hw w hwt))).hasDerivAt

theorem analytic_sample {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : Family} {C R : ℝ}
    (hp : Bands ψ C) {u : ℂ → Profile} (hc : ∀ z ∈ Ω, Bound ψ (u z) R)
    (hu : Holomorphic Ω u) {f : Profile} (hf : Continuous f)
    (hk : HasCompactSupport f) (y : ℝ) :
    DifferentiableOn ℂ (fun z => MellinSampling.inverse (f * u z) y) Ω := by
  let F (z : ℂ) (x : ℝ) := f x * u z x *
    Complex.exp (↑(2 * π * y * x) * Complex.I)
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hk
  apply differentiable_integral hΩ (F:=F) _ _ (hi.norm.mul_const (evalConstant*R))
  · intro z hz x
    simp only [F,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact mul_le_mul_of_nonneg_left ((hc z hz).eval hp x) (norm_nonneg _)
  · intro z hz
    have hs := (hc z hz).cont
    exact (hf.mul hs).mul (show Continuous (fun x:ℝ => Complex.exp (↑(2*π*y*x) * Complex.I)) by fun_prop)
  · intro x
    exact (differentiableOn_const _ |>.mul (hu x)).mul (differentiableOn_const _)

#print axioms analytic_sample

end
end SectionNine

