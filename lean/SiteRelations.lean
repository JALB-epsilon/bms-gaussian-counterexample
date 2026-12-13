import SiteScale

/-!
# Choosing lifts with few additive relations

We average over a finite Cartesian product of candidate digits. A
nontrivial equality pins at least one variable after the others are
fixed. Replacing that pinned coordinate by an arbitrary value gives
an injection into the entire sample space. Counting the images bounds
the average number of nontrivial equalities.
-/

open Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive

open Finset

abbrev Quad (ι : Type) := ι × ι × ι × ι

variable {ι X : Type}

def addsUp (a : ι → ℤ) (p : Quad ι) : Prop :=
  a p.1 + a p.2.1 = a p.2.2.1 + a p.2.2.2

instance (a : ι → ℤ) (p : Quad ι) : Decidable (addsUp a p) := by unfold addsUp; infer_instance

/-- Number of ordered solutions to aᵣ+aₛ=aᵤ+aᵥ. -/
def energy [Fintype ι] (a : ι → ℤ) : ℕ :=
  ((Finset.univ : Finset (Quad ι)).filter (addsUp a)).card

def paired (p : Quad ι) : Prop :=
  (p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2) ∨ (p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1)

instance [DecidableEq ι] (p : Quad ι) : Decidable (paired p) := by unfold paired; infer_instance

lemma energy_le_all [Fintype ι] (a : ι → ℤ) : energy a ≤ Fintype.card ι ^ 4 := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp only [card_univ,Quad,Fintype.card_prod]
  ring

private lemma paired_count (ι : Type) [Fintype ι] [DecidableEq ι] :
    ((univ : Finset (Quad ι)).filter paired).card ≤ 2 * Fintype.card ι ^ 2 := by
  let U := (univ : Finset (ι × ι))
  let f (p : ι × ι) : Quad ι := (p.1,p.2,p.1,p.2)
  let g (p : ι × ι) : Quad ι := (p.1,p.2,p.2,p.1)
  have hh : ((univ : Finset (Quad ι)).filter paired) ⊆ U.image f ∪ U.image g := by
    rintro ⟨a,b,c,d⟩ hp
    have hm : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := (mem_filter.mp hp).2
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨_,mem_univ (a,b),rfl⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_,mem_univ (a,b),rfl⟩))
  refine (card_le_card hh).trans ((card_union_le _ _).trans ?_)
  refine (add_le_add (card_image_le (s := U) (f := f))
    (card_image_le (s := U) (f := g))).trans_eq ?_
  simp only [U,card_univ,Fintype.card_prod]
  ring

private lemma pinned {p : Quad ι} (hp : ¬ paired p) :
    ∃ i : ι, ∀ a b : ι → ℤ, addsUp a p → addsUp b p →
      (∀ j, j ≠ i → a j = b j) → a i = b i := by
  rcases p with ⟨r,s,u,v⟩
  change ¬ ((r = u ∧ s = v) ∨ (r = v ∧ s = u)) at hp
  have hi : ∃ i : ι, ((i = r ∨ i = s) ∧ i ≠ u ∧ i ≠ v) ∨
      ((i = u ∨ i = v) ∧ i ≠ r ∧ i ≠ s) := by
    by_contra! h
    have hr := h r
    have hs := h s
    have hu := h u
    have hv := h v
    grind
  obtain ⟨i,hi⟩ := hi
  refine ⟨i,?_⟩
  intro a b ha hb he
  change a r + a s = a u + a v at ha
  change b r + b s = b u + b v at hb
  have hr : r = i ∨ a r = b r := (eq_or_ne r i).imp_right (he r)
  have hs : s = i ∨ a s = b s := (eq_or_ne s i).imp_right (he s)
  have hu : u = i ∨ a u = b u := (eq_or_ne u i).imp_right (he u)
  have hv : v = i ∨ a v = b v := (eq_or_ne v i).imp_right (he v)
  grind

variable [Fintype ι] [DecidableEq ι] [Fintype X]

private lemma pinned_card (a : ι → X → ℤ) (ha : ∀ i, Function.Injective (a i))
    (p : Quad ι) (hp : ¬ paired p) :
    ((univ : Finset (ι → X)).filter (fun w => addsUp (fun i => a i (w i)) p)).card *
      Fintype.card X ≤ Fintype.card (ι → X) := by
  obtain ⟨i,hi⟩ := pinned hp
  let E := (univ : Finset (ι → X)).filter (fun w => addsUp (fun i => a i (w i)) p)
  let f (t : E × X) := Function.update (t.1.val) i (t.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨w,hw⟩,x⟩ ⟨⟨v,hv⟩,y⟩ h
    change Function.update w i x = Function.update v i y at h
    have he (j : ι) (hj : j ≠ i) : w j = v j := by
      simpa only [Function.update_of_ne hj] using congrFun h j
    have hxy : x = y := by simpa only [Function.update_self] using congrFun h i
    have hi' : w i = v i := ha i (hi _ _ (mem_filter.mp hw).2 (mem_filter.mp hv).2
      (fun j hj => congrArg (a j) (he j hj)))
    have hwv : w = v := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · exact hi'
      · exact he j hj
    subst v y
    rfl
  simpa only [Fintype.card_prod,Fintype.card_coe,E] using Fintype.card_le_of_injective f hf


/-- A candidate relation need only be counted if it projects to an
admissible parent relation. On average each nontrivial candidate costs
at most the reciprocal of the number of digit choices. -/
theorem choose_sparse [Nonempty X] (a : ι → X → ℤ) (ha : ∀ i, Function.Injective (a i))
    (T : Finset (Quad ι))
    (hs : ∀ (w : ι → X) (p : Quad ι), addsUp (fun i => a i (w i)) p → p ∈ T)
    (ht : T.card ≤ 2 * Fintype.card ι ^ 2 * Fintype.card X) :
    ∃ w : ι → X, energy (fun i => a i (w i)) ≤ 4 * Fintype.card ι ^ 2 := by
  let Ω := Fintype.card (ι → X)
  let n := Fintype.card ι
  let L := Fintype.card X
  let E (p : Quad ι) := (univ : Finset (ι → X)).filter
    (fun w => addsUp (fun i => a i (w i)) p)
  have hb (p : Quad ι) : (E p).card * L ≤
      (if paired p then 1 else 0)*Ω*L + (if p ∈ T then 1 else 0)*Ω := by
    by_cases hp : paired p
    · rw [if_pos hp,one_mul]
      exact le_add_right (Nat.mul_le_mul_right _ (card_le_univ _))
    rw [if_neg hp,zero_mul,zero_mul,zero_add]
    by_cases hm : p ∈ T
    · rw [if_pos hm,one_mul]
      exact pinned_card a ha p hp
    have hz : E p = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw =>
      hm (hs w p (mem_filter.mp hw).2)
    rw [hz,card_empty,zero_mul,if_neg hm,zero_mul]
  have he : ∑ w : ι → X, energy (fun i => a i (w i)) = ∑ p, (E p).card := by
    simp only [energy,E,card_filter]
    exact sum_comm
  have hu : (∑ w : ι → X, energy (fun i => a i (w i))) * L ≤ Ω * (4*n^2) * L := by
    rw [he,sum_mul]
    refine (sum_le_sum (fun p _ => hb p)).trans ?_
    rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,← card_filter,← card_filter]
    have he' : (univ.filter fun p => p ∈ T) = T := by ext; simp
    rw [he']
    exact (add_le_add (Nat.mul_le_mul_right L
      (Nat.mul_le_mul_right Ω (paired_count ι))) (Nat.mul_le_mul_right Ω ht)).trans_eq
        (by unfold L n; ring)
  have hl : 0 < L := Fintype.card_pos
  have h := le_of_mul_le_mul_right hu hl
  by_contra! hbad
  have he' : (∑ _ : ι → X, 4*n^2) < ∑ w : ι → X, energy (fun i => a i (w i)) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun w _ => hbad w)
  rw [sum_const,card_univ,smul_eq_mul] at he'
  exact not_lt_of_ge h he'

omit [DecidableEq ι] in
/-- At most 16 child quadruples lie over each parent quadruple. -/
theorem lift_card {κ : Type} [Fintype κ] (a : κ → ℤ) (par : ι → κ) (bit : ι → Fin 2)
    (hin : ∀ i j, par i = par j → bit i = bit j → i = j) :
    ((univ : Finset (Quad ι)).filter (addsUp (a ∘ par))).card ≤ 16 * energy a := by
  let F (p : Quad ι) : Quad (Fin 2) × Quad κ :=
    ((bit p.1,bit p.2.1,bit p.2.2.1,bit p.2.2.2),
      (par p.1,par p.2.1,par p.2.2.1,par p.2.2.2))
  let T := (univ : Finset (Quad (Fin 2))) ×ˢ ((univ : Finset (Quad κ)).filter (addsUp a))
  have ht : T.card = 16*energy a := by
    rw [card_product,card_univ,energy]
    simp [Quad,Fintype.card_prod]
  rw [← ht]
  apply card_le_card_of_injOn F
  · intro p hp
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩⟩
  · rintro ⟨r,s,u,v⟩ _ ⟨i,j,k,l⟩ _ hh
    simp only [F,Prod.mk.injEq] at hh ⊢
    exact ⟨hin _ _ hh.2.1 hh.1.1,hin _ _ hh.2.2.1 hh.1.2.1,
      hin _ _ hh.2.2.2.1 hh.1.2.2.1,hin _ _ hh.2.2.2.2 hh.1.2.2.2⟩

end SectionFive
