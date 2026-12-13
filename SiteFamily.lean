import SiteLift

/-!
# A simultaneous hierarchy of signed grids

Choose a sign for each root and use that sign throughout its first two
generations. The exact digit and size conditions hold for every choice
of root signs. Later levels use the sparse lifts. The resulting Tree
exposes the residue classes needed by Sections 6 and 10.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)

abbrev Signs := ZMod (S.n 0) → Bool

/-- Root ancestor of a node. -/
def root : ∀ ℓ, ZMod (S.n ℓ) → ZMod (S.n 0)
  | 0, i => i
  | ℓ+1, i => root ℓ (S.parent ℓ i)

lemma root_val (ℓ : ℕ) (i : ZMod (S.n ℓ)) : (S.root ℓ i).val = i.val / 2^ℓ := by
  induction ℓ with
  | zero => simp [root]
  | succ ℓ ih => rw [root,ih,parent_val,Nat.div_div_eq_div_mul,pow_succ']

/-- The unsigned initial lift uses the first candidate in every position. -/
def seed : ∀ ℓ, ZMod (S.n ℓ) → ℤ
  | 0, i => S.digit 0 i 0
  | ℓ+1, i => S.raw (ℓ+1) i (seed ℓ (S.parent ℓ i)) 0

lemma seed_step (ℓ : ℕ) (i : ZMod (S.n (ℓ+1))) :
    S.seed (ℓ+1) i = S.seed ℓ (S.parent ℓ i) + 5^S.D ℓ * S.digit (ℓ+1) i 0 := rfl

lemma seed_unit (ℓ : ℕ) (i : ZMod (S.n ℓ)) : ¬ (5:ℤ) ∣ S.seed ℓ i := by
  induction ℓ with
  | zero => exact S.digit_unit _ _ _
  | succ ℓ ih =>
    rw [S.seed_step,dvd_add_left (dvd_mul_of_dvd_left Level.period_unit _)]
    exact ih _

lemma seed_near (ℓ : ℕ) (i : ZMod (S.n ℓ)) : S.Near ℓ i (S.seed ℓ i) := by
  induction ℓ with
  | zero =>
    simpa only [seed,raw,depth_zero,pow_zero,one_mul,zero_add] using
      S.raw_near 0 i (b := 0) (by simp) 0
  | succ ℓ ih =>
    apply S.raw_near
    change |(S.seed ℓ (S.parent ℓ i):ℝ)| ≤ 5^S.D ℓ
    linarith [(S.size (ih (S.parent ℓ i))).2,S.small_parent ℓ,S.M_pos ℓ]

def initialSite (s : S.Signs) (ℓ : ℕ) (i : ZMod (S.n ℓ)) : Sites 5 :=
  signed ⟨S.seed ℓ i,S.seed_unit ℓ i⟩ (s (S.root ℓ i))

lemma initial_near (s : S.Signs) (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    S.Near ℓ i (S.initialSite s ℓ i).val := by
  rw [Near,initialSite,signed_abs]
  exact S.seed_near ℓ i

def initial (s : S.Signs) (ℓ : ℕ) (hℓ : ℓ ≤ 2) : S.Level ℓ where
  site := S.initialSite s ℓ
  near := S.initial_near s ℓ
  inj := S.signed_injective_early hℓ _ (S.initial_near s ℓ)
  sparse := fun h => False.elim (by omega)

lemma initial_lift (s : S.Signs) (ℓ : ℕ) (hℓ : ℓ+1 ≤ 2) :
    Lift (S.initial s ℓ (by omega)) (S.initial s (ℓ+1) hℓ) := by
  constructor
  · intro i
    simp only [initial,initialSite,root,SectionSix.agree.signed_iff]
    change 5^S.D ℓ ∣ S.seed (ℓ+1) i - S.seed ℓ (S.parent ℓ i)
    rw [S.seed_step,add_sub_cancel_left]
    exact dvd_mul_right _ _
  · intro i
    simp only [initial,initialSite,root,SectionSix.agree.signed_iff]
    change ¬ 5^(S.D ℓ+1) ∣ S.seed (ℓ+1) i - S.seed ℓ (S.parent ℓ i)
    rw [S.seed_step,add_sub_cancel_left,pow_succ,
      mul_dvd_mul_iff_left (by positivity : (5:ℤ)^S.D ℓ ≠ 0)]
    exact S.digit_unit _ _ _

def levels (s : S.Signs) : ∀ ℓ, S.Level ℓ
  | 0 => S.initial s 0 (by decide)
  | 1 => S.initial s 1 (by decide)
  | 2 => S.initial s 2 (by decide)
  | ℓ+3 => (levels s (ℓ+2)).next (by omega)

lemma levels_initial (s : S.Signs) {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    S.levels s ℓ = S.initial s ℓ hℓ := by interval_cases ℓ <;> rfl

lemma levels_lift (s : S.Signs) (ℓ : ℕ) : Lift (S.levels s ℓ) (S.levels s (ℓ+1)) := by
  match ℓ with
  | 0 => exact S.initial_lift s 0 (by decide)
  | 1 => exact S.initial_lift s 1 (by decide)
  | ℓ+2 => exact (S.levels s (ℓ+2)).lift_next (by omega)

/-- Concrete tree for every root sign assignment. -/
def tree (s : S.Signs) : Tree where
  n := S.n
  pos := S.n_pos
  site ℓ := (S.levels s ℓ).site
  H := S.H
  D := S.D
  M := S.M
  parent := S.parent
  first := S.H_first
  range := S.H_range
  gap := S.depth_gap
  distinct ℓ := (S.levels s ℓ).distinct
  inherits ℓ := (S.levels_lift s ℓ).inherits
  leaves ℓ := (S.levels_lift s ℓ).leaves
  size ℓ i := by
    have ht := (S.levels s ℓ).size i
    have := S.M_pos ℓ
    constructor <;> linarith
  positive := S.M_pos
  grows := S.grows
  light := S.light
  unbounded := S.M_unbounded

lemma tree_relative (s : S.Signs) (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    |(|(((S.tree s).site ℓ i).val:ℝ)| / S.target ℓ i - 1)| ≤ 1 / (S.N:ℝ)^300 := by
  exact S.relative ((S.levels s ℓ).near i)

lemma tree_size (s : S.Signs) (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    S.M ℓ/6 ≤ |(((S.tree s).site ℓ i).val:ℝ)| ∧
    |(((S.tree s).site ℓ i).val:ℝ)| ≤ 3*S.M ℓ/2 := (S.levels s ℓ).size i

lemma tree_separation (s : S.Signs) {ℓ : ℕ} (hℓ : ℓ ≤ 2)
    (i j : ZMod (S.n ℓ) × Bool) (h : i ≠ j) :
    S.M ℓ / (100*S.N) ≤
      |(((S.tree s).anchor ℓ i).val:ℝ) - ((S.tree s).anchor ℓ j).val| :=
  S.early_gap hℓ _ (S.levels s ℓ).near i j h

theorem tree_energy (s : S.Signs) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ((Finset.univ : Finset (Quad (ZMod (S.n ℓ)))).filter
      (fun p => ((S.tree s).site ℓ p.1).val + ((S.tree s).site ℓ p.2.1).val =
        ((S.tree s).site ℓ p.2.2.1).val + ((S.tree s).site ℓ p.2.2.2).val)).card ≤
      4 * (Fintype.card (ZMod (S.n ℓ)))^2 := by
  rw [ZMod.card]
  exact (S.levels s ℓ).sparse hℓ

theorem tree_summable (s : S.Signs) {J : ℝ} (hJ : (S.N:ℝ)^200 ≤ J) :
    Summable (fun i : Node S.n => S.sampleMass i.1 / rho 5 J ^ ((S.tree s).grid.level i)) :=
  S.sampleMass_summable hJ

end SectionFive.Scale
