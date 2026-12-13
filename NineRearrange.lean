import NineNormal

/-!
# Grouping the terms under a band integral

Normal convergence lets the band integral pass through the sum. Each
term is then assigned to a level, a sign and a point on the lattice.
All terms with no last class go in a separate sum. This order permits
the grid estimate before taking the supremum over the bands.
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

theorem Normal.probe_sum {ι : Type*} [Countable ι] {F : ι → Profile} {ψ : Family} {C : ℝ}
    (h : Normal F) (hp : Bands ψ C) (k : ℕ) (y : ℝ) :
    HasSum (fun i => probe ψ (F i) k y) (probe ψ (total F) k y) := by
  let H (i : ι) (ξ : ℝ) := part ψ k (F i) ξ * osc y ξ
  have hi (i : ι) : Integrable (H i) :=
    MellinSampling.integrable_inverse_kernel (hp.part_cont k (h.cont i))
      (hp.part_compact k _) y
  obtain ⟨d,hd,hb⟩ := h.majorant (-(2 * dyad k)) (2 * dyad k)
  have hk : Integrable (fun ξ => ‖cutoff ψ k ξ‖) := ((hp.cont k).integrable_of_hasCompactSupport (hp.compact _)).norm
  have hs : Summable (fun i => ∫ ξ, ‖H i ξ‖) := by
    apply (hd.mul_left (∫ ξ, ‖cutoff ψ k ξ‖)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro i
    rw [←integral_mul_const]
    apply integral_mono (hi i).norm (hk.mul_const _)
    intro ξ
    simp only [H,part,Pi.mul_apply,norm_mul,norm_osc,mul_one]
    by_cases hx : cutoff ψ k ξ = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left
      (hb i ξ (Window.sub (hp.support _ (subset_tsupport _ hx)))) (norm_nonneg _)
  have he : (∫ ξ, ∑' i, H i ξ) = probe ψ (total F) k y := by
    simp only [H,part,Pi.mul_apply,tsum_mul_right,tsum_mul_left,
      probe,total,inverse,osc]
  rw [←he]
  exact hasSum_integral_of_summable_integral_norm hi hs


namespace Lattice
variable (t : Tree)
abbrev Tiles := Σ ℓ : ℕ, Bool × ℤ × Fin (t.n ℓ)
abbrev SumIndex := Tiles t ⊕ Unit

def node (ℓ : ℕ) (τ : Bool) (r : Fin (t.n ℓ)) : Node t.n := ⟨ℓ,r.val,τ⟩
def pack (g : ℤ) (i : Node t.n) : Tiles t :=
  ⟨i.1,i.2.2,g,⟨i.2.1.val,i.2.1.val_lt⟩⟩

theorem unpack (g : ℤ) (i : Node t.n) :
    ((pack t g i).2.2.1,node t (pack t g i).1 (pack t g i).2.1 (pack t g i).2.2.2) =
      (g,i) := by
  rcases i with ⟨ℓ,r,τ⟩
  simp [pack,node]
  exact ZMod.natCast_zmod_val r

@[simp] theorem repack (g : ℤ) (ℓ : ℕ) (τ : Bool) (r : Fin (t.n ℓ)) :
    pack t g (node t ℓ τ r) = ⟨ℓ,τ,g,r⟩ := by
  simp [pack,node,ZMod.val_cast_of_lt r.isLt]

def destination (j : ℤ × Site) : SumIndex t :=
  match owner t j.2 with
  | some i => Sum.inl (pack t j.1 i)
  | none => Sum.inr ()

@[simp] theorem destination_none (j : ℤ × Site) :
    destination t j = Sum.inr () ↔ owner t j.2 = none := by
  unfold destination
  cases owner t j.2 <;> simp

theorem destination_tile (j : ℤ × Site) (ℓ : ℕ) (τ : Bool) (p : ℤ × Fin (t.n ℓ)) :
    destination t j = Sum.inl ⟨ℓ,τ,p⟩ ↔ j.1 = p.1 ∧ owner t j.2 = some (node t ℓ τ p.2) := by
  constructor
  · unfold destination
    cases hh : owner t j.2 with
    | none => simp
    | some i =>
      intro he
      have hu := unpack t j.1 i
      rw [Sum.inl.inj he] at hu
      exact ⟨(congrArg Prod.fst hu).symm,congrArg some (congrArg Prod.snd hu).symm⟩
  · rintro ⟨hg,hi⟩
    simp [destination,hi,hg]

def row (F : ℤ × Site → ℂ) (ℓ : ℕ) (τ : Bool) (p : ℤ × Fin (t.n ℓ)) :=
  ∑' m : Site, {m | owner t m = some (node t ℓ τ p.2)}.indicator
    (fun m => F (p.1,m)) m

def group (F : ℤ × Site → ℂ) (ℓ : ℕ) (τ : Bool) :=
  ∑' p : ℤ × Fin (t.n ℓ), row t F ℓ τ p

def exterior (F : ℤ × Site → ℂ) :=
  ∑' j : ℤ × Site, {j | owner t j.2 = none}.indicator F j

def fiber (F : ℤ × Site → ℂ) (i : SumIndex t) :=
  ∑' j : ↥(destination t ⁻¹' {i}), F j.val

variable {F : ℤ × Site → ℂ} {v : ℂ}

theorem fiber_outside (F : ℤ × Site → ℂ) :
    fiber t F (Sum.inr ()) = exterior t F := by
  have he : destination t ⁻¹' {Sum.inr ()} = {j | owner t j.2 = none} := by
    ext j
    simp
  rw [fiber,tsum_subtype,he]
  rfl

theorem fiber_tile (h : Summable F) (ℓ : ℕ) (τ : Bool) (p : ℤ × Fin (t.n ℓ)) :
    fiber t F (Sum.inl ⟨ℓ,τ,p⟩) = row t F ℓ τ p := by
  have he : destination t ⁻¹' {Sum.inl (⟨ℓ,τ,p⟩ : Tiles t)} =
      {j | j.1 = p.1 ∧ owner t j.2 = some (node t ℓ τ p.2)} := by
    ext j
    simp [destination_tile]
  rw [fiber,tsum_subtype,he,(h.indicator _).tsum_prod,tsum_eq_single p.1]
  · apply tsum_congr
    intro m
    simp [Set.indicator]
  · intro g hg
    simp [Set.indicator,hg]

theorem rows_summable (h : Summable F) (ℓ : ℕ) (τ : Bool) :
    Summable (row t F ℓ τ) := by
  have hf : Summable (fiber t F) := (h.hasSum.tsum_fiberwise (destination t)).summable
  have hs : Summable (fiber t F ∘ Sum.inl) := hf.comp_injective Sum.inl_injective
  exact ((hs.sigma_factor ℓ).prod_factor τ).congr (fun p => fiber_tile t h ℓ τ p)

theorem exterior_zero (h : ∀ g m, owner t m = none → F (g,m) = 0) : exterior t F = 0 := by
  rw [exterior,show (0:ℂ) = ∑' _ : ℤ × Site, (0:ℂ) from tsum_zero.symm]
  apply tsum_congr
  rintro ⟨g,m⟩
  by_cases hm : owner t m = none
  · simp [Set.indicator, hm, h g m hm]
  · simp [Set.indicator,hm]

theorem split (h : HasSum F v) :
    HasSum (fun ℓ => ∑ τ : Bool, group t F ℓ τ) (v - exterior t F) := by
  have hf : HasSum (fiber t F) v := h.tsum_fiberwise (destination t)
  have hs : Summable (fiber t F ∘ Sum.inl) := hf.summable.comp_injective Sum.inl_injective
  have he : (∑' i, fiber t F (Sum.inl i)) = v - exterior t F := by
    apply eq_sub_iff_add_eq.mpr
    have he := (hs.tsum_sum (hf.summable.comp_injective Sum.inr_injective)).symm.trans hf.tsum_eq
    simpa only [tsum_fintype (fun i : Unit => _),Fintype.sum_unique,
      show (default : Unit) = () from rfl,fiber_outside] using he
  rw [←he]
  erw [hs.tsum_sigma]
  apply hs.sigma.hasSum.congr_fun
  intro ℓ
  have hl := hs.sigma_factor ℓ
  rw [hl.tsum_prod,tsum_fintype]
  simp only [Function.comp_apply,fiber_tile t h.summable,group]

end Lattice

#print axioms Normal.probe_sum
#print axioms Lattice.split
end
end SectionNine
