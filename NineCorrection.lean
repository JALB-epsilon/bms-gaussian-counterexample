import NineQ

/-!
# Solution of the continuous equation from the band estimates

The operator in this file is the actual normalized Mellin equation. The
inputs are bounds on the initial term and on differences over the ball.
The proof constructs one holomorphic branch on a whole disk and retains
the conjugation symmetry required for a real probability law.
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


/-- Fixed data of a harmonic construction before the offset is chosen. -/
structure System where
  η : Measure Units₅
  prob : IsProbabilityMeasure η
  J : ℝ
  pos : 0 < J
  U : ℝ
  B : ℝ → ℝ
  even : ∀ ξ, B (-ξ) = B ξ
  nz : ∀ ξ, B ξ ≠ 0
  scheme : Scheme
  ψ : Family
  Cψ : ℝ
  bands : Bands ψ Cψ
  H : ℕ → ℝ
  L : ℝ
  estimates : SampleBounds scheme ψ J L H

attribute [instance] System.prob

namespace System

variable (S : System) {r R P : ℝ}

def equation (z : ℂ) (u : Profile) : Profile := Q S.η S.J S.U S.B z (S.scheme.lift u)
def advance (z : ℂ) (u : Profile) := u - S.equation z u

/-- Quantitative analytic input. Both inequalities concern explicit
functions on the real line. -/
structure Estimates (r R P : ℝ) : Prop where
  disk : 0 < r
  radius : r ≤ 1/4
  ball_nonneg : 0 ≤ R
  nonneg : 0 ≤ P
  size : ∀ z ∈ ball (0:ℂ) r, 2 * (P * ‖z‖^2) ≤ R
  origin : ∀ z ∈ ball (0:ℂ) r, Bound S.ψ (S.equation z 0) (P * ‖z‖^2)
  difference : ∀ z ∈ ball (0:ℂ) r, ∀ {u v : Profile} {D : ℝ},
    Bound S.ψ u R → Bound S.ψ v R → Bound S.ψ (u-v) D →
    Bound S.ψ ((u-v) - (S.equation z u - S.equation z v)) (D/2)

/-- All offsets are solved by one branch. The norms and the radius are
common to every scale and site. -/
structure Branch (r R P : ℝ) (u : ℂ → Profile) : Prop where
  solves : ∀ z ∈ ball (0:ℂ) r, ∀ ξ, S.equation z (u z) ξ = 0
  bound : ∀ z ∈ ball (0:ℂ) r, Bound S.ψ (u z) R
  small : ∀ z ∈ ball (0:ℂ) r, Bound S.ψ (u z) (2*P * ‖z‖^2)
  analytic : Holomorphic (ball 0 r) u
  even : ∀ z ∈ ball (0:ℂ) r, u (-z) = u z
  real : ∀ z : ℝ, (z:ℂ) ∈ ball 0 r → Hermitian (u z)

variable {S}

lemma Estimates.contract (h : Estimates S r R P) (z : ℂ) (hz : z ∈ ball (0:ℂ) r) :
    Contraction S.ψ (S.advance z) R (P*‖z‖^2) := by
  refine ⟨h.size z hz,?_,?_⟩
  · simpa only [advance,zero_sub] using (h.origin z hz).neg
  · intro u v D hu hv hd
    unfold advance
    rw [show u - S.equation z u - (v - S.equation z v) =
      (u-v) - (S.equation z u - S.equation z v) by abel]
    exact h.difference z hz hu hv hd

lemma Estimates.analytic (h : Estimates S r R P) {u : ℂ → Profile}
    (hc : ∀ z ∈ ball (0:ℂ) r, Bound S.ψ (u z) R)
    (hu : Holomorphic (ball 0 r) u) :
    Holomorphic (ball 0 r) (fun z => S.advance z (u z)) := by
  have hs (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : ‖z‖ ≤ 1/4 :=
    (show ‖z‖ < r by simpa using hz).le.trans h.radius
  have hq := Q_holo S.η S.pos S.U S.B (mul_nonneg S.estimates.nonneg h.ball_nonneg)
    isOpen_ball hs (D:=fun z => S.scheme.lift (u z))
    (fun z hz => S.estimates.global (hc _ hz))
    (S.scheme.lift_holo isOpen_ball S.bands hc hu)
  exact fun ξ => (hu ξ).sub (hq ξ)

lemma Estimates.iterate_holo (h : Estimates S r R P) (n : ℕ) :
    Holomorphic (ball 0 r) (fun z => iterate (S.advance z) n) := by
  induction n with
  | zero => exact fun _ => differentiableOn_const _
  | succ n ih =>
    simp only [iterate_succ]
    exact h.analytic (fun z hz => (h.contract z hz).in_ball S.bands n) ih

lemma iterate_real (S : System) (z : ℝ) (n : ℕ) :
    Hermitian (iterate (S.advance z) n) := by
  induction n with
  | zero => exact Hermitian.zero
  | succ n ih =>
    rw [iterate_succ]
    exact ih.sub (Q_hermitian S.η S.U S.pos z (S.scheme.lift_paired ih) S.even)

theorem Estimates.solve (h : Estimates S r R P) :
    ∃ u, Branch S r R P u := by
  classical
  have hs (z : ℂ) : ∃ u, z ∈ ball (0:ℂ) r →
      Solution S.ψ (S.advance z) R (P*‖z‖^2) u := by
    by_cases hz : z ∈ ball (0:ℂ) r
    · obtain ⟨u,hu⟩ := (h.contract z hz).solve S.bands
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun hh => (hz hh).elim⟩
  choose u hu using hs
  refine ⟨u,?_,fun z hz => (hu _ hz).bound,?_,
    holomorphic_limit isOpen_ball S.bands hu h.iterate_holo,?_,?_⟩
  · intro z hz ξ
    have he := (hu z hz).fixed
    unfold advance at he
    simpa using congrFun (sub_eq_self.mp he) ξ
  · intro z hz
    rw [mul_assoc]
    exact (hu _ hz).quadratic
  · intro z hz
    have hm : -z ∈ ball (0:ℂ) r := by simpa using hz
    apply (hu z hz).unique _ (hu _ hm).bound
    simpa only [advance,equation,Q_even] using (hu _ hm).fixed
  · intro z hz ξ
    have ht := (hu z hz).tendsto
    apply tendsto_nhds_unique (ht (-ξ))
    have hn := (Complex.continuous_conj.tendsto _).comp (ht ξ)
    apply hn.congr'
    exact Eventually.of_forall (fun n => (S.iterate_real z n ξ).symm)

def samples (S : System) (u : ℂ → Profile) : ℂ → Samples :=
  fun z => S.scheme.lift (u z)

theorem Estimates.outputs (h : Estimates S r R P) (lam : ℝ)
    (h0 : AtomicMellin.F (padicZ S.η S.J) S.J 0 = lam)
    (hf : ∀ k : ℤ, k ≠ 0 → AtomicMellin.F (padicZ S.η S.J) S.J k = 0) :
    ∃ D : ℂ → Samples,
      ReturnBridge.PowerData S.η S.J lam (S.L * (2*P)) S.U S.B D ∧
      SectionTen.SamplesOn S.scheme.grid S.J D r (fun i => S.L * (2*P) * S.H i.1) := by
  obtain ⟨u,hu⟩ := h.solve
  have h2 := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.nonneg
  refine ⟨S.samples u, ⟨S.pos,mul_nonneg S.estimates.nonneg h2,?_,h0,hf,S.nz,?_⟩,
    S.estimates.samplesOn h.disk h2 hu.small
      (S.scheme.lift_holo isOpen_ball S.bands hu.bound hu.analytic) hu.even hu.real⟩
  · filter_upwards [ball_mem_nhds (0:ℂ) h.disk] with z hz
    intro g m
    apply (S.estimates.global (hu.small z hz) g m).trans
    simp only [mul_assoc,le_refl]
  · filter_upwards [ball_mem_nhds (0:ℂ) h.disk] with z hz
    exact hu.solves z hz

end System

#print axioms System.Estimates.solve
#print axioms System.Estimates.outputs

end
end SectionNine

