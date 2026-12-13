import NineCauchy

/-!
# Higher-order terms in the change of the site rates

The difference of the nonlinear factors is a difference of two values
of a single holomorphic function of the displacement. A derivative bound
on a convex disk gives the estimate uniformly on a complex neighborhood
of each frequency band. Cauchy's estimate supplies the scaled derivatives.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open AtomicMellin (Sites Units₅ step step_pos padicZ reflect rho)
open ContinuousMellin (Site Samples)
open Metric
open scoped AtomicMellin
open AtomicMellin (siteWeight displacement base_five_bound padicZ_lower_bound)
open ContinuousMellin (attenuation offset cellWeight relError s twist Q siteSymbol frequencySum)


namespace ComplexBand
open System (bracket remainder)
variable {e s₀ d d' : ℂ} {M J R : ℝ} {k : ℕ}

def tangent (s₀ e u : ℂ) := (1+e) * Complex.exp (s₀*u) - 1

theorem tangent_deriv (h : s₀ ≠ 0) (e u : ℂ) :
    HasDerivAt (fun d => bracket s₀ e d - d) (tangent s₀ e u) u := by
  have he := (((((hasDerivAt_id' u).const_mul s₀).cexp.const_mul (1+e)).sub_const
    1).div_const s₀).sub (hasDerivAt_id' u)
  convert he using 1
  unfold tangent
  field_simp

theorem tangent_bound (e : ℂ) (hw : ‖s₀*d‖ ≤ M) :
    ‖tangent s₀ e d‖ ≤ 3 * Real.exp M * (M + ‖e‖) := by
  have hm := (norm_nonneg _).trans hw
  have hE := Real.one_le_exp hm
  have he := (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hw)
  have ht : Real.exp M + 2 ≤ 3*Real.exp M := by linarith
  rw [tangent,show (1+e)*Complex.exp (s₀*d)-1 =
    (Complex.exp (s₀*d)-1) + Complex.exp (s₀*d)*e by ring,mul_add (3*Real.exp M)]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add ((exp_bound hw).trans (mul_le_mul ht hw (norm_nonneg _) (by positivity)))
    (mul_le_mul_of_nonneg_right (he.trans (by linarith)) (norm_nonneg _))

theorem remainder_bound (h : s₀ ≠ 0) (e : ℂ) (hd : ‖d‖ ≤ R) (hd' : ‖d'‖ ≤ R)
    (hM : ‖s₀‖ * R ≤ M) :
    ‖remainder s₀ e d d'‖ ≤ 3*Real.exp M*(M+‖e‖)*‖d-d'‖ := by
  have hu (w : ℂ) (hw : w ∈ closedBall (0:ℂ) R) :
      ‖tangent s₀ e w‖ ≤ 3*Real.exp M * (M+‖e‖) := by
    apply tangent_bound
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) (norm_nonneg _)).trans hM
  have hv := (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (tangent_deriv h e w).hasDerivWithinAt)
    hu (mem_closedBall_zero_iff.mpr hd') (mem_closedBall_zero_iff.mpr hd)
  rw [remainder,show bracket s₀ e d - bracket s₀ e d' - (d-d') =
    (bracket s₀ e d-d)-(bracket s₀ e d'-d') by abel]
  exact hv

theorem bracket_diff (e d : ℂ) :
    DifferentiableOn ℂ (fun w => bracket (rate w) e d) domain := by
  have h := rate_diff.differentiableOn (s:=domain)
  exact (((h.mul_const d).cexp.const_mul _).sub_const _).div h (fun _ hw => hw)

theorem higher_symbol (hJ : 0 < J) (k : ℕ) (e : ℂ)
    (hd : ‖d‖ ≤ R) (hd' : ‖d'‖ ≤ R) (hM : 32*dyad k*R ≤ M) :
    Symbol k (loss * (3*Real.exp M * (M+‖e‖) * ‖d-d'‖))
      (fun ξ => remainder (s J (step 5 J) ξ) e d d') := by
  have hr := (norm_nonneg _).trans hd
  have hk := dyad_pos k
  have hm := (show 0 ≤ 32*dyad k*R by positivity).trans hM
  let f := fun w => remainder (rate w) e d d'
  have hf : DifferentiableOn ℂ f domain :=
    ((bracket_diff e d).sub (bracket_diff e d')).sub_const _
  have he : (fun ξ => remainder (s J (step 5 J) ξ) e d d') = trace f := by
    funext ξ
    simp only [trace,f,rate_real hJ]
  rw [he]
  apply symbol hf (by positivity)
  intro x hx w hw
  exact remainder_bound (disk_domain hx hw) _ hd hd'
    ((mul_le_mul_of_nonneg_right (rate_disk hx hw).2 hr).trans hM)

theorem origin_symbol (hJ : 0 < J) (k : ℕ) (e : ℂ) :
    Symbol k (loss * (2*‖e‖)) (fun ξ => e / s J (step 5 J) ξ) := by
  let f (w : ℂ) := e / rate w
  have hf : DifferentiableOn ℂ f domain :=
    (differentiableOn_const _).div rate_diff.differentiableOn (fun _ hw => hw)
  have he : (fun ξ => e / s J (step 5 J) ξ) = trace f := by
    funext ξ
    simp only [trace,f,rate_real hJ]
  rw [he]
  apply symbol hf (by positivity)
  intro x hx w hw
  have hh : 1/2 ≤ ‖rate w‖ := by linarith [(rate_disk hx hw).1,dyad_one k]
  rw [show f w = _ from rfl,norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hh).trans (le_of_eq (by ring))

#print axioms higher_symbol
#print axioms origin_symbol
end ComplexBand
end
end SectionNine
