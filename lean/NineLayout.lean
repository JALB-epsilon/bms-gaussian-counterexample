import NineGrid

/-!
# The concrete sampling scheme for the continuous equation

A layout combines the hierarchy of integer representatives, its envelope
and the bounds on individual symbols. It fixes all normalizations in the
continuous equation before solving for the displacement.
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
open SectionFive (Scale)
open SectionSeven (Cost X Dominant SiteBounds Exterior T P sampling main adjusted envelope levelWeight)
open MellinSampling (grid inverse phase)
open Lattice (node observe group)

def samplingConstant := sampleConstant bandConstant bandConstant

theorem samplingConstant_nonneg : 0 ≤ samplingConstant :=
  sampleConstant_nonneg bandConstant_pos.le bandConstant_pos.le

/-- The assumptions on the Mellin symbols are shared with the integer
equation. The grid, cutoffs and the sampled norm bound are constructed. -/
structure Layout where
  scale : Scale
  signs : scale.Signs
  η : Measure Units₅
  prob : IsProbabilityMeasure η
  J : ℝ
  large : (scale.N:ℝ)^200 ≤ J
  U : ℝ
  W : ℕ → ℝ
  v : ℕ → ℝ
  E : ℕ → ℕ → ℝ
  C : ℝ
  levels : Dominant scale.n scale.N W v E C
  sites : SiteBounds (scale.tree signs) η J U scale.N W v E C

attribute [instance] Layout.prob

namespace Layout

variable (A : Layout)

abbrev t := A.scale.tree A.signs
def N := (A.scale.N:ℝ)
def B := envelope A.W A.v
def scheme := sampling A.t A.v
def H := sampleMass A.t.n
def wt := levelWeight A.t.n A.E

theorem two : 2 ≤ A.N := by unfold N;linarith [A.scale.real_large]
theorem one : 1 ≤ A.N := le_trans (by norm_num) A.two
theorem positive : 0 < A.N := zero_lt_one.trans_le A.one
theorem pos : 0 < A.J := (pow_pos A.positive 200).trans_le A.large
theorem nonneg : 0 ≤ A.C := A.levels.positive
theorem cont : Continuous A.B := A.levels.cont

def system : System where
  η := A.η
  prob := A.prob
  J := A.J
  pos := A.pos
  U := A.U
  B := A.B
  even := A.levels.even
  nz := fun ξ => (A.levels.pos ξ).ne'
  scheme := A.scheme
  ψ := partition
  Cψ := bandConstant
  bands := partition_bands
  H := A.H
  L := samplingConstant
  estimates := hierarchy_samples A.scale A.signs (fun ℓ => SectionSeven.a * A.v ℓ) A.large

theorem npos (ℓ : ℕ) : 0 < (A.t.n ℓ:ℝ) := Nat.cast_pos.mpr (A.t.pos _)
theorem nlarge (ℓ : ℕ) : A.N ≤ A.t.n ℓ := Nat.cast_le.mpr (A.scale.n_large _)
theorem nz (ℓ : ℕ) : (A.t.n ℓ:ℂ) ≠ 0 := by exact_mod_cast (A.t.pos ℓ).ne'
theorem Xpos (k ℓ : ℕ) : 0 < X A.t.n k ℓ := div_pos (dyad_pos _) (A.npos _)
theorem Hpos (ℓ : ℕ) : 0 < A.H ℓ := A.scheme.mass_pos ℓ
theorem Hle (ℓ : ℕ) : A.H ℓ ≤ 1 := A.scheme.mass_le ℓ

theorem width (ℓ : ℕ) : (A.t.n ℓ:ℝ)^2 ≤ A.t.M ℓ := by
  change (A.scale.n ℓ:ℝ)^2 ≤ A.scale.M ℓ
  induction ℓ with
  | zero =>
    rw [A.scale.n_zero,SectionFive.Scale.M,A.scale.depth_zero,zero_add]
    exact (pow_le_pow_right₀ A.one (by decide : 2 ≤ 2000)).trans A.scale.d_power.1
  | succ ℓ ih =>
    rw [A.scale.n_succ,A.scale.M_ratio]
    push_cast
    have hh : (4:ℝ) ≤ 5^A.scale.jump ℓ := by
      have hj : 1 ≤ A.scale.jump ℓ := by
        unfold SectionFive.Scale.jump
        have := A.scale.d_large
        omega
      exact (by norm_num : (4:ℝ) ≤ 5^1).trans (pow_le_pow_right₀ (by norm_num) hj)
    rw [mul_pow,mul_comm]
    exact mul_le_mul ih (by norm_num;exact hh) (by norm_num) (A.scale.M_pos _).le

theorem mass_four (k ℓ : ℕ) :
    dyad k^4*A.H ℓ ≤ A.N^4 * (1+X A.t.n k ℓ)^4 := by
  have hn := A.npos ℓ
  have hx := A.Xpos k ℓ
  by_cases hl : ℓ = 0
  · subst ℓ
    have h0 : (A.t.n 0:ℝ) = A.N := by
      change (A.scale.n 0:ℝ) = A.scale.N
      rw [A.scale.n_zero]
    rw [show A.H 0 = 1 by rfl,mul_one,←mul_pow]
    apply pow_le_pow_left₀ (dyad_pos _).le
    rw [X,h0,mul_add,mul_one,mul_div_cancel₀ _ A.positive.ne']
    exact le_add_of_nonneg_left A.positive.le
  · have he : A.H ℓ = 1 / (A.t.n ℓ:ℝ)^4 := if_neg hl
    rw [he,mul_one_div,←div_pow]
    exact (pow_le_pow_left₀ hx.le (le_add_of_nonneg_left zero_le_one) 4).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ A.one))

theorem mass_one (k ℓ : ℕ) : dyad k*A.H ℓ ≤ A.N * (1+X A.t.n k ℓ) := by
  have hn := A.npos ℓ
  have hx := A.Xpos k ℓ
  have hk := dyad_pos k
  by_cases hl : ℓ = 0
  · subst ℓ
    have h0 : (A.t.n 0:ℝ) = A.N := by
      change (A.scale.n 0:ℝ) = A.scale.N
      rw [A.scale.n_zero]
    rw [show A.H 0 = 1 by rfl,mul_one,X,h0,mul_add,mul_one,mul_div_cancel₀ _ A.positive.ne']
    exact le_add_of_nonneg_left A.positive.le
  · have he : A.H ℓ = 1 / (A.t.n ℓ:ℝ)^4 := if_neg hl
    rw [he,mul_one_div]
    exact (div_le_div_of_nonneg_left hk.le hn (le_self_pow₀
      (A.one.trans (A.nlarge _)) (by decide : (4:ℕ) ≠ 0))).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left
        (by positivity) A.one))


theorem point (ℓ : ℕ) (τ : Bool) (p : ℤ × Fin (A.t.n ℓ)) :
    (p.1:ℝ) - A.scheme.x (node A.t ℓ τ p.2) = grid p := by
  change (p.1:ℝ) - (((p.2.val:ZMod (A.t.n ℓ)).val:ℝ) / A.t.n ℓ) = _
  rw [ZMod.val_cast_of_lt p.2.isLt]
  rfl

theorem class_bound {u : Profile} {D : ℝ} (hu : Bound partition u D)
    (g : ℤ) (i : Node A.t.n) {m : Site} (hm : owner A.t m = some i) :
    ‖A.scheme.lift u g m‖ ≤ samplingConstant * A.H i.1 * D / (1+|(g:ℝ)|)^2 := by
  by_cases hh : ∃ j, A.t.grid.hits j m
  · obtain ⟨j,hj⟩ := hh
    have he := Option.some.inj ((owner_inner A.t hj).symm.trans hm)
    subst j
    rw [A.scheme.lift_hit hj]
    exact A.system.estimates.bound hu _ _
  · rw [A.scheme.lift_miss (not_exists.mp hh),norm_zero]
    have := A.Hpos i.1
    have := hu.nonneg
    have := samplingConstant_nonneg
    positivity

theorem outside_zero (u : Profile) (g : ℤ) {m : Site} (hm : owner A.t m = none) :
    A.scheme.lift u g m = 0 := by
  apply A.scheme.lift_miss
  intro i hi
  have he := hm.symm.trans (owner_inner A.t hi)
  contradiction

/-- The translation U+x and the sampling shift g−x combine into U+g.
The factor n in T cancels exactly against the factor 1/n in wave. -/
theorem wave_series (f : ℤ × Site → Profile) (ℓ : ℕ) (τ : Bool)
    (p : ℤ × Fin (A.t.n ℓ)) (m : Site) :
    A.system.series f (p.1,m) =
      wave p (T A.η A.J A.U A.B A.scheme (node A.t ℓ τ p.2) m * f (p.1,m)) := by
  let i := node A.t ℓ τ p.2
  have hn := A.nz ℓ
  funext ξ
  have he : phase (grid p) ξ * twist ξ (A.U + A.scheme.x i) =
      twist ξ p.1 * twist ξ A.U := by
    unfold phase twist
    rw [←Complex.exp_add,←Complex.exp_add,←A.point ℓ τ]
    dsimp only [i]
    congr 1
    push_cast
    ring
  change twist ξ p.1 * (twist ξ A.U / (A.B ξ:ℂ) * baseSymbol A.η A.J ξ m) *
      f (p.1,m) ξ = (A.t.n ℓ:ℂ)⁻¹ * phase (grid p) ξ *
      ((A.t.n ℓ:ℂ) * twist ξ (A.U + A.scheme.x i) / (A.B ξ:ℂ) *
        baseSymbol A.η A.J ξ m * f (p.1,m) ξ)
  calc
    _ = (twist ξ p.1 * twist ξ A.U) / (A.B ξ:ℂ) *
        baseSymbol A.η A.J ξ m * f (p.1,m) ξ := by ring
    _ = _ := by rw [←he]; field_simp

end Layout

#print axioms Layout.wave_series
#print axioms Layout.mass_four
#print axioms Layout.class_bound
end
end SectionNine
