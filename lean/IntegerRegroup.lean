import ExteriorBands
import CircleGrid
import DiscreteEquation

/-!
# Decomposition of normalized integer harmonics

Each integer unit belongs to a unique last class, or to the exterior.
The phase in the grid mean reverses the translation of T by r/n.
Absolute convergence of the original sum therefore justifies summing
first in each class, then over the two signs and the whole grid, and
finally over the levels. This step precedes the Taylor estimates.
-/
noncomputable section
namespace SectionSeven

open Set Real Complex Filter MeasureTheory SectionNine IntegerBands SignedGrid
open SectionFive (Scale)
open ContinuousMellin (Site twist)
open AtomicMellin (Units₅ step padicZ displacement siteWeight)
open scoped AtomicMellin

variable {S : Scale} {s : S.Signs} {J : ℝ} {δ : S.Shift}

/-- Absolute convergence at a node holds even before restricting to its last class. -/
theorem T_summable (h : S.DensityInputs J δ) (hs : S.Balanced s) (i : Node S.n) (ξ : ℝ) :
    Summable (fun m => T (S.eta s J δ) J S.U (envelope S.W S.v)
      (sampling (S.tree s) S.v) i m ξ) := by
  letI := h.probability hs
  exact (base_summable (S.eta s J δ) h.J_pos ξ).of_norm.mul_left _

namespace IntegerFibers

/-- The same index as the signed grid, reordered for the grid sum. -/
abbrev Levels (S : Scale) := Σ ℓ : ℕ, Bool × ZMod (S.n ℓ)
abbrev Index (S : Scale) := Sum (Levels S) Unit

def toLevel (i : Node S.n) : Levels S := ⟨i.1,i.2.2,i.2.1⟩
def toNode (l : Levels S) : Node S.n := ⟨l.1,l.2.2,l.2.1⟩

def dest (s : S.Signs) (m : Site) : Index S :=
  match owner (S.tree s) m with
  | none => Sum.inr ()
  | some i => Sum.inl (toLevel (S := S) i)

lemma dest_none (s : S.Signs) (m : Site) :
    dest s m = Sum.inr () ↔ owner (S.tree s) m = none := by
  unfold dest
  cases owner (S.tree s) m <;> simp

lemma dest_level (s : S.Signs) (m : Site) (ℓ : ℕ) (τ : Bool) (r : ZMod (S.n ℓ)) :
    dest s m = Sum.inl ⟨ℓ,τ,r⟩ ↔ owner (S.tree s) m = some ⟨ℓ,r,τ⟩ := by
  constructor
  · unfold dest
    cases ho : owner (S.tree s) m with
    | none => simp
    | some i =>
      intro he
      exact congrArg some (congrArg (toNode (S := S)) (Sum.inl.inj he))
  · intro ho
    simp [dest,ho,toLevel]

def fiber (s : S.Signs) (F : Site → ℂ) (i : Index S) :=
  ∑' m : ↥(dest s ⁻¹' {i}), F m.val

lemma fiber_eq (s : S.Signs) (F : Site → ℂ) (i : Index S) :
    fiber s F i = ∑' m, (dest s ⁻¹' {i}).indicator F m := by
  rw [fiber,tsum_subtype]

lemma exterior (s : S.Signs) (J : ℝ) (δ : S.Shift) (k : ℤ) :
    fiber s (fun m => outside (S.eta s J δ) J S.U (envelope S.W S.v) m k) (Sum.inr ()) =
      outsideSum S s J δ k := by
  have he : dest s ⁻¹' {Sum.inr ()} = {m | owner (S.tree s) m = none} := by
    ext m
    simp [dest_none]
  rw [fiber_eq,he,outsideSum]
  apply tsum_congr
  intro m
  simp [Set.indicator]

/-- The original phase sum and the base symbol use slightly different expressions
for the real part of the Mellin frequency. They agree because J times step is a. -/
lemma base_sum (h : S.DensityInputs J δ) (hs : S.Balanced s) (k : ℤ) :
    HasSum (fun m => outside (S.eta s J δ) J S.U (envelope S.W S.v) m k)
      (normalized J S.U (envelope S.W S.v) (S.eta s J δ) k) := by
  letI := h.probability hs
  let η := S.eta s J δ
  have he : (∑' m, baseSymbol η J k m) = AtomicMellin.F (padicZ η J) J k := by
    apply tsum_congr
    intro m
    rw [baseSymbol,SectionNine.baseSymbol,affine_eq h.J_pos,affine,a]
    push_cast
    ring_nf
  rw [normalized,mul_div_right_comm,← he]
  exact (base_summable η h.J_pos k).of_norm.hasSum.mul_left _

lemma wave_cancel (S : Scale) (ℓ : ℕ) (r : ZMod (S.n ℓ)) (k : ℤ) :
    mode k r * twist k (S.U + S.x ℓ r) = twist k S.U := by
  rw [mode_formula,twist,twist,← Complex.exp_add,Scale.x]
  push_cast
  congr 1
  ring

lemma point (s : S.Signs) (J : ℝ) (δ : S.Shift)
    (ℓ : ℕ) (τ : Bool) (r : ZMod (S.n ℓ)) (k : ℤ) (m : Site) :
    outside (S.eta s J δ) J S.U (envelope S.W S.v) m k =
      (S.n ℓ:ℂ)⁻¹ * (mode k r * T (S.eta s J δ) J S.U (envelope S.W S.v)
        (sampling (S.tree s) S.v) ⟨ℓ,r,τ⟩ m k) := by
  let b := baseSymbol (S.eta s J δ) J k m
  let B := (envelope S.W S.v k : ℂ)
  change twist k S.U / B * b =
    (S.n ℓ:ℂ)⁻¹ * (mode k r * ((S.n ℓ:ℂ) * twist k (S.U + S.x ℓ r) / B * b))
  have hn : (S.n ℓ:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (S.n_pos ℓ).ne'
  rw [← wave_cancel S ℓ r k]
  simp only [div_eq_mul_inv]
  field_simp

lemma inner (s : S.Signs) (J : ℝ) (δ : S.Shift)
    (ℓ : ℕ) (τ : Bool) (r : ZMod (S.n ℓ)) (k : ℤ) :
    fiber s (fun m => outside (S.eta s J δ) J S.U (envelope S.W S.v) m k)
      (Sum.inl ⟨ℓ,τ,r⟩) =
      (S.n ℓ:ℂ)⁻¹ * (mode k r * sumWithin (fun m => owner (S.tree s) m = some ⟨ℓ,r,τ⟩)
        (T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) ⟨ℓ,r,τ⟩) k) := by
  have he : dest s ⁻¹' {Sum.inl (⟨ℓ,τ,r⟩ : Levels S)} =
      {m | owner (S.tree s) m = some ⟨ℓ,r,τ⟩} := by
    ext m
    simp [dest_level]
  rw [fiber_eq,he,sumWithin,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro m
  by_cases hm : owner (S.tree s) m = some ⟨ℓ,r,τ⟩
  · simp only [Set.indicator,mem_setOf_eq,hm,if_true]
    exact point s J δ ℓ τ r k m
  · simp [Set.indicator,hm]

end IntegerFibers

open IntegerFibers

/-- Signed grid decomposition of one normalized harmonic, including frequency zero.
The series over levels converges absolutely. -/
theorem regroup (h : S.DensityInputs J δ) (hs : S.Balanced s) (k : ℤ) :
    HasSum (fun ℓ => ∑ τ : Bool, gridMean (fun r : ZMod (S.n ℓ) =>
      sumWithin (fun m => owner (S.tree s) m = some ⟨ℓ,r,τ⟩)
        (T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) ⟨ℓ,r,τ⟩)) k)
      (normalized J S.U (envelope S.W S.v) (S.eta s J δ) k - outsideSum S s J δ k) := by
  let F := fun m => outside (S.eta s J δ) J S.U (envelope S.W S.v) m k
  let v := normalized J S.U (envelope S.W S.v) (S.eta s J δ) k
  have hf : HasSum (fiber s F) v := (base_sum h hs k).tsum_fiberwise (dest s)
  have hu : Summable (fiber s F ∘ Sum.inl) := hf.summable.comp_injective Sum.inl_injective
  have he : (∑' i, fiber s F (Sum.inl i)) = v - outsideSum S s J δ k := by
    apply eq_sub_iff_add_eq.mpr
    have he := (hu.tsum_sum (hf.summable.comp_injective Sum.inr_injective)).symm.trans hf.tsum_eq
    simpa only [tsum_fintype (fun i : Unit => _),Fintype.sum_unique,
      show (default : Unit) = () from rfl,F,exterior] using he
  rw [←he]
  erw [hu.tsum_sigma]
  apply hu.sigma.hasSum.congr_fun
  intro ℓ
  have hl := hu.sigma_factor ℓ
  rw [hl.tsum_prod,tsum_fintype]
  simp only [Function.comp_apply,F,IntegerFibers.inner,tsum_fintype,gridMean,Finset.mul_sum]

#print axioms T_summable
#print axioms regroup
end SectionSeven
