import CircleSynthesis
import EightSymbols
import CircleTotal

/-!
# Exact linearized grid average

A signed level has a single constant term at zero, its diagonal
first variation, and an alias term. The smooth shift cutoff equals
one at every surviving alias and zero on the diagonal support.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SectionEight
open IntegerBands SignedGrid SectionSeven SectionNine Filter
open SectionFive (Scale)
open scoped Topology ComplexConjugate

variable (S : Scale) {u : Seq}

def onGrid (δ : S.Shift) (ℓ : ℕ) (τ : Bool) : Seq :=
  gridMean (fun r : ZMod (S.n ℓ) => samples (model S δ ⟨ℓ,r,τ⟩))

def aliases (δ : S.Shift) (ℓ : ℕ) (τ : Bool) : Seq :=
  gridMean (fun r : ZMod (S.n ℓ) =>
    samples (model S δ ⟨ℓ,r,τ⟩ * shiftCut S.n ℓ))

def atZero (ℓ : ℕ) (τ : Bool) (i : ℤ) : ℂ :=
  if i=0 then phaseRatio S.v ℓ τ * P S.W S.v ℓ τ 0 else 0

def diagonal (u : Seq) (ℓ : ℕ) (τ : Bool) (i : ℤ) : ℂ :=
  P S.W S.v ℓ τ i * theta S ℓ i * u i

lemma synthesis_linear (hu : RealSequence u) (ℓ : ℕ) (τ : Bool) (i : ℤ)
    (hi : 4*i.natAbs < 3*S.n ℓ) :
    onGrid S (displacement S u) ℓ τ i = atZero S ℓ τ i + diagonal S u ℓ τ i := by
  let v := sign τ * (a*S.v ℓ)
  let Q := P S.W S.v ℓ τ i
  have he := linear_grid a_pos v (indices S ℓ) (theta S ℓ) u Q
    (fun m => (index_iff S ℓ m).mp) (theta_off S ℓ) i hi
  have hz : (if i = 0 then phase v * Q else 0) = atZero S ℓ τ i := by
    by_cases h : i = 0 <;> simp [h,atZero,v,Q,grid_phase]
  rw [hz] at he
  refine Eq.trans ?_ he
  unfold onGrid gridMean
  change (S.n ℓ:ℂ)⁻¹ * (∑ r : ZMod (S.n ℓ), mode i r * (phaseRatio S.v ℓ τ * Q *
    (1 + affine i * SectionSix.paired (displacement S u ℓ r) τ))) = _
  simp_rw [displacement_signed S hu,←rate_integer,←grid_phase]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  unfold v
  ring

lemma aliases_eq (δ : S.Shift) (ℓ : ℕ) (τ : Bool) (i : ℤ) :
    aliases S δ ℓ τ i = onGrid S δ ℓ τ i * shiftCut S.n ℓ i := by
  simp only [aliases,onGrid,gridMean,samples,Pi.mul_apply,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma main_alias_split (hu : RealSequence u) (ℓ : ℕ) (τ : Bool) :
    onGrid S (displacement S u) ℓ τ =
      atZero S ℓ τ + diagonal S u ℓ τ + aliases S (displacement S u) ℓ τ := by
  funext i
  rw [Pi.add_apply,Pi.add_apply,aliases_eq]
  by_cases h : |(i:ℝ)| ≤ (S.n ℓ:ℝ)/2
  · have hh : (2:ℝ) * (i.natAbs:ℝ) ≤ S.n ℓ := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      linarith
    have hh' : 2*i.natAbs ≤ S.n ℓ := by exact_mod_cast hh
    have hn := S.n_pos ℓ
    rw [shiftCut_zero S.n S.n_pos h, mul_zero,add_zero]
    exact synthesis_linear S hu ℓ τ i (by omega)
  have h0 : i ≠ 0 := by
    intro hi
    apply h
    rw [hi,Int.cast_zero,abs_zero]
    positivity
  have ht : theta S ℓ i = 0 := levelCut_high S.n S.n_pos
    (by linarith [Nat.cast_nonneg (α:=ℝ) (S.n ℓ)])
  have hz : atZero S ℓ τ i + diagonal S u ℓ τ i = 0 := by
    simp [atZero,h0,diagonal,ht]
  rw [hz,zero_add]
  by_cases hi : 4*i.natAbs < 3*S.n ℓ
  · rw [synthesis_linear S hu ℓ τ i hi,hz,zero_mul]
  · have hh : (3:ℝ) * S.n ℓ ≤ 4*(i.natAbs:ℝ) := by exact_mod_cast le_of_not_gt hi
    rw [Nat.cast_natAbs,Int.cast_abs] at hh
    rw [shiftCut_one S.n S.n_pos (by linarith),mul_one]

#print axioms main_alias_split
end SectionEight
