import SevenSymbols

/-!
# Combining the three real-line operator estimates

The radius in the profile variable is N⁻²⁰ and the radius in the
offset is N⁻¹⁶. The constants in these estimates are independent
of the two radii. The combination gives a contraction by a factor
of at most one half on a common ball.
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

open AbsoluteMoment.UniformCorrection
namespace System

variable (S : System)

def weight (ξ : ℝ) (i : ℤ × Site) :=
  twist ξ i.1 * SectionSeven.outside S.η S.J S.U S.B i.2 ξ

def linear (u : Profile) (ξ : ℝ) :=
  ∑' i : ℤ × Site, S.weight ξ i * S.scheme.lift u i.1 i.2

def residual (z : ℂ) (u v : Profile) : Profile :=
  (S.equation z u - S.equation z v) - S.linear (u-v)

/-- The three estimates of Section 9, with the two input bounds
specialized to the largest admissible radius. -/
structure Bounds (N C : ℝ) : Prop where
  positive : 0 ≤ C
  start : ∀ z : ℂ, ‖z‖ ≤ 1/N^16 → Bound S.ψ (S.equation z 0) (C*N^10*‖z‖^2)
  first : ∀ {u : Profile} {D : ℝ}, Bound S.ψ u D →
    Bound S.ψ (u - S.linear u) (3*C/N^10 * D)
  higher : ∀ z : ℂ, ‖z‖ ≤ 1/N^16 → ∀ {u v : Profile} {D : ℝ},
    Bound S.ψ u (1/N^20) → Bound S.ψ v (1/N^20) → Bound S.ψ (u-v) D →
    Bound S.ψ (S.residual z u v) (C*N^10*(1/N^20 + 1/N^20 + ‖z‖^2)*D)

variable {S} {N C : ℝ}

theorem disk_le_quarter (hn : 2 ≤ N) : 1/N^16 ≤ 1/4 := by
  have h : (2:ℝ)^16 ≤ N^16 := pow_le_pow_left₀ (by norm_num) hn _
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h;linarith)

theorem Bounds.estimates (h : S.Bounds N C) (hn : 2 ≤ N) (hb : 12*C ≤ N^2) :
    S.Estimates (1/N^16) (1/N^20) (C*N^10) := by
  have h1 : 1 ≤ N := by linarith
  have hn' : 0 < N := by linarith
  have hc := h.positive
  refine ⟨by positivity,disk_le_quarter hn,by positivity,by positivity,?_,?_,?_⟩
  · intro z hz
    exact origin_budget h1 hc hb (disk_budget z (mem_ball_zero_iff.mp hz).le)
  · intro z hz
    exact h.start z (mem_ball_zero_iff.mp hz).le
  · intro z hz u v D hu hv hd
    have hz' := (mem_ball_zero_iff.mp hz).le
    have hL := h.first hd
    have hE := h.higher z hz' hu hv hd
    rw [show (u-v) - (S.equation z u - S.equation z v) =
      ((u-v) - S.linear (u-v)) - S.residual z u v by unfold residual;abel]
    apply (hL.sub S.bands hE).mono
    rw [←add_mul,div_eq_mul_one_div D,mul_comm D]
    exact mul_le_mul_of_nonneg_right
      (lipschitz_budget h1 hc hb (disk_budget z hz') le_rfl le_rfl) hd.nonneg

end System

#print axioms System.Bounds.estimates
end
end SectionNine
