import NineRearrange
import SevenCost

/-!
# Estimates for one signed level

Remove the common oscillating phase and normalization at one grid point.
The sum over all representatives keeps four powers of kernel decay.
The lattice bound then costs 1+K/n for a whole level. The same proof
allows a principal term to be subtracted at each anchor.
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

open SectionSix (Tree)
open MellinSampling (grid inverse phase)
open SectionSeven (Cost X)

variable {ψ : Family} {C D : ℝ} {k n : ℕ} {y : ℝ}

def modulate (x : ℝ) (a : ℂ) (f : Profile) (ξ : ℝ) := a * phase x ξ * f ξ

theorem probe_modulate (ψ : Family) (f : Profile) (a : ℂ) (x : ℝ) (k : ℕ) (y : ℝ) :
    probe ψ (modulate x a f) k y = a * probe ψ f k (y-x) := by
  have he (t : ℝ) : phase x t * osc y t = osc (y-x) t := by
    unfold phase osc
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold probe inverse
  erw [←integral_const_mul]
  congr 1
  funext t
  change cutoff ψ k t * (a * phase x t * f t) * osc y t =
    a * (cutoff ψ k t * f t * osc (y-x) t)
  rw [←he]
  ring

def wave (p : ℤ × Fin n) (f : Profile) : Profile := modulate (grid p) (n:ℂ)⁻¹ f

theorem probe_wave [NeZero n] (ψ : Family) (p : ℤ × Fin n)
    (f : Profile) (k : ℕ) (y : ℝ) :
    (n:ℂ) * probe ψ (wave p f) k y = probe ψ f k (y-grid p) := by
  rw [wave,probe_modulate,mul_inv_cancel_left₀ (by exact_mod_cast (NeZero.ne n))]

theorem grid_of_row [NeZero n] (hp : Bands ψ C) (hD : 0 ≤ D)
    (F : ℤ × Fin n → ℂ)
    (hF : ∀ p : ℤ × Fin n, ‖(n:ℂ) * F p‖ ≤
      1024*C*(D/(1+|(p.1:ℝ)|)^2)*dyad k/(1+dyad k*|y-grid p|)^4) :
    (1+|y|)^2 * ‖∑' p, F p‖ ≤ 8192*C*D*(1+dyad k/n) := by
  have hc := hp.nonneg
  have hh := MellinSampling.weighted_grid_bound (dyad_one k)
    (D:=1024*C*D) (by positivity) y (fun p => (n:ℂ)*F p)
    (fun p => by rw [mul_div_assoc (1024*C) D]; exact hF p)
  rw [tsum_mul_left,inv_mul_cancel_left₀ (by exact_mod_cast (NeZero.ne n))] at hh
  exact hh.2.trans (le_of_eq (by ring))

theorem grid_wave [NeZero n] (hp : Bands ψ C) (hD : 0 ≤ D)
    {f : ℤ × Fin n → Profile}
    (hf : ∀ p, Symbol k (D/(1+|(p.1:ℝ)|)^2) (f p)) (y : ℝ) :
    (1+|y|)^2 * ‖∑' p, probe ψ (wave p (f p)) k y‖ ≤
      8192*C*D*(1+dyad k/n) := by
  apply grid_of_row hp hD
  intro p
  rw [probe_wave]
  exact hp.kernel (by positivity) (hf p) _

namespace Lattice
variable (t : Tree)

def atAnchor (i : Node t.n) (m : Site) (f : Profile) :=
  if m = t.grid.anchor i then f else 0

theorem anchor_owned (i : Node t.n) : owner t (t.grid.anchor i) = some i :=
  owner_inner t (by simp [SectionTen.Grid.hits])

def observe (ψ : Family) (k : ℕ) (y : ℝ) (F : ℤ × Site → Profile) (j : ℤ × Site) :=
  probe ψ (F j) k y

theorem row_delta {F : ℤ × Site → Profile} {ℓ : ℕ} {τ : Bool} {p : ℤ × Fin (t.n ℓ)}
    (hp : Bands ψ C) (hs : Summable (observe ψ k y F))
    {G : Profile} {H : Site → Profile}
    (h : Cost k D (fun m => owner t m = some (node t ℓ τ p.2)) H)
    (he : ∀ m, owner t m = some (node t ℓ τ p.2) →
      F (p.1,m) = wave p (H m + atAnchor t (node t ℓ τ p.2) m G))
    (hc : Continuous G) :
    ‖(t.n ℓ:ℂ) * (row t (observe ψ k y F) ℓ τ p - probe ψ (wave p G) k y)‖ ≤
      1024*C*D*dyad k/(1+dyad k*|y-grid p|)^4 := by
  let i := node t ℓ τ p.2
  let A := {m | owner t m = some i}
  let B (m : Site) := A.indicator (fun m => observe ψ k y F (p.1,m)) m
  have hb : Summable B := (hs.prod_factor p.1).indicator A
  let L (m : Site) := if m = t.grid.anchor i then probe ψ G k (y-grid p) else 0
  have hl : HasSum L (probe ψ G k (y-grid p)) := hasSum_ite_eq _ _
  have hh := (hb.hasSum.mul_left (t.n ℓ:ℂ)).sub hl
  rw [mul_sub,probe_wave]
  have heq : (t.n ℓ:ℂ) * row t (observe ψ k y F) ℓ τ p - probe ψ G k (y-grid p) =
      ∑' m, A.indicator (fun m => probe ψ (H m) k (y-grid p)) m := by
    symm
    apply HasSum.tsum_eq
    apply hh.congr_fun
    intro m
    by_cases hm : m ∈ A
    · have hc' : Continuous (H m) := by
        obtain ⟨_,_,_,_,hH⟩ := h
        exact (hH m hm).smooth.continuous
      have hm' : owner t m = some (node t ℓ τ p.2) := hm
      unfold B
      rw [indicator_of_mem hm,indicator_of_mem hm,observe,he m hm',probe_wave]
      unfold L
      by_cases ha : m = t.grid.anchor i
      · rw [atAnchor,if_pos ha,hp.probe_add hc' hc,if_pos ha,add_sub_cancel_right]
      · rw [atAnchor,if_neg ha,add_zero,if_neg ha,sub_zero]
    · have ha : m ≠ t.grid.anchor i := by
        rintro rfl
        exact hm (anchor_owned t i)
      simp only [B,L,indicator_of_notMem hm,if_neg ha,mul_zero,sub_zero]
  rw [heq]
  exact h.kernel hp _


theorem group_delta {F : ℤ × Site → Profile} {ℓ : ℕ} {τ : Bool}
    (hp : Bands ψ C) (hF : Normal F)
    {G : ℤ × Fin (t.n ℓ) → Profile}
    (hG : Normal (fun p => wave p (G p))) (hc : ∀ p, Continuous (G p))
    (hD : 0 ≤ D)
    (h : ∀ p : ℤ × Fin (t.n ℓ), ∃ H : Site → Profile,
      Cost k (D/(1+|(p.1:ℝ)|)^2) (fun m => owner t m = some (node t ℓ τ p.2)) H ∧
      ∀ m, owner t m = some (node t ℓ τ p.2) →
        F (p.1,m) = wave p (H m + atAnchor t (node t ℓ τ p.2) m (G p))) (y : ℝ) :
    (1+|y|)^2 * ‖group t (observe ψ k y F) ℓ τ -
      probe ψ (total (fun p => wave p (G p))) k y‖ ≤
        8192*C*D*(1+X t.n k ℓ) := by
  have hs : Summable (observe ψ k y F) := (hF.probe_sum hp k y).summable
  have hg := hG.probe_sum hp k y
  rw [group, ←hg.tsum_eq,← (rows_summable t hs ℓ τ).tsum_sub hg.summable]
  apply grid_of_row hp hD
  intro p
  obtain ⟨H,hH,he⟩ := h p
  exact row_delta t hp hs hH he (hc p)

/-- The uncorrected case takes a zero principal term. -/
theorem group_bound {F : ℤ × Site → Profile} {ℓ : ℕ} {τ : Bool}
    (hp : Bands ψ C) (hF : Normal F) (hD : 0 ≤ D)
    (h : ∀ p : ℤ × Fin (t.n ℓ), ∃ H : Site → Profile,
      Cost k (D/(1+|(p.1:ℝ)|)^2) (fun m => owner t m = some (node t ℓ τ p.2)) H ∧
      ∀ m, owner t m = some (node t ℓ τ p.2) → F (p.1,m) = wave p (H m)) (y : ℝ) :
    (1+|y|)^2 * ‖group t (observe ψ k y F) ℓ τ‖ ≤
        8192*C*D*(1+X t.n k ℓ) := by
  apply grid_of_row hp hD
  intro p
  obtain ⟨H,hH,he⟩ := h p
  have hz : ∀ m, atAnchor t (node t ℓ τ p.2) m 0 = 0 := by
    intro m
    simp [atAnchor]
  have hh := row_delta t hp (hF.probe_sum hp k y).summable hH
    (G:=0) (fun m hm => by rw [hz,add_zero]; exact he m hm) continuous_zero
  simpa only [wave,modulate,probe,part,Pi.zero_apply,mul_zero,inverse,
    Pi.mul_apply,zero_mul,integral_zero,sub_zero] using hh

end Lattice

#print axioms Lattice.group_delta
#print axioms Lattice.group_bound
end
end SectionNine
