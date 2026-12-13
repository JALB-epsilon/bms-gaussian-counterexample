import SiteLevel

/-!
# Choosing a sparse lift at every late level

A child relation projects to an exact parent relation. Each parent
quadruple allows at most 16 candidate child quadruples. At level three,
the N^10 choices per digit absorb even the unrestricted count n₂^4.
From then on, the quadratic bound propagates by induction.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


variable {ℓ : ℕ}

def bit (ℓ : ℕ) (i : ZMod (S.n ℓ)) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

variable {S}
namespace Level

variable (A : S.Level ℓ)

private lemma energy_room (hℓ : 2 ≤ ℓ) :
    16 * energy (fun i => (A.site i).val) ≤ 2 * (S.n (ℓ+1))^2 * S.L := by
  rw [S.n_succ,L]
  have hn := S.large
  rcases hℓ.eq_or_lt with rfl | hlt
  · refine (Nat.mul_le_mul_left 16 (energy_le_all _)).trans ?_
    rw [ZMod.card,n]
    have h8 : 32 ≤ S.N^8 := le_trans (by omega : 32 ≤ S.N) (Nat.le_self_pow (by decide) _)
    calc
      _ = 2 * (2 * (2^2*S.N))^2 * (S.N^2*32) := by ring
      _ ≤ 2 * (2 * (2^2*S.N))^2 * (S.N^2*S.N^8) := by gcongr
      _ = _ := by ring
  · refine (Nat.mul_le_mul_left 16 (A.sparse hlt)).trans ?_
    have h8 : 8 ≤ S.N^10 := le_trans (by omega : 8 ≤ S.N) (Nat.le_self_pow (by decide) _)
    calc
      _ = 2 * (2*S.n ℓ)^2 * 8 := by ring
      _ ≤ _ := by gcongr

/-- A choice of all child digits with the required fourth moment count. -/
theorem sparse_digits (hℓ : 2 ≤ ℓ) :
    ∃ w : ZMod (S.n (ℓ+1)) → ZMod S.L,
      energy (fun i => (A.child i (w i)).val) ≤ 4*(S.n (ℓ+1))^2 := by
  let a := fun i => (A.site i).val
  let b := fun i z => (A.child i z).val
  let T := Finset.univ.filter (addsUp (a ∘ S.parent ℓ))
  have hb (i) : Function.Injective (b i) := S.raw_injective _ _ _
  have ht : T.card ≤ 16 * energy a := lift_card a (S.parent ℓ) (S.bit (ℓ+1))
    (fun _ _ hp he => S.parent_eq hp (congrArg Fin.val he))
  have hs := choose_sparse b hb T
    (fun w p h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.parent_relation w p h⟩)
    (by rw [ZMod.card,ZMod.card]; exact ht.trans (A.energy_room hℓ))
  simpa only [b,ZMod.card] using hs

/-- Every admissible late level has an admissible successor. -/
theorem lift_exists (hℓ : 2 ≤ ℓ) : ∃ B : S.Level (ℓ+1), Lift A B := by
  obtain ⟨w,hw⟩ := A.sparse_digits hℓ
  exact ⟨⟨fun i => A.child i (w i),fun i => A.child_near i (w i),A.child_inj w,
    fun _ => hw⟩,fun i => A.child_inherits i (w i),fun i => A.child_leaves i (w i)⟩

def next (hℓ : 2 ≤ ℓ) := Classical.choose (A.lift_exists hℓ)

lemma lift_next (hℓ : 2 ≤ ℓ) : Lift A (A.next hℓ) := Classical.choose_spec (A.lift_exists hℓ)

end Level

end SectionFive.Scale

