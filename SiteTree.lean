import SectionTen
import UnitDensity

/-!
# Nested signed sites and disjoint sampling cylinders

A site is a signed integer prime to five. The second sign in the grid
selects that integer or its opposite. The class at depth H−1 controls
the earlier layers. The smaller class at D+2 controls the sampled
correction. Every descendant leaves the latter at digit D+1.
-/
open Set Real Complex Filter MeasureTheory Metric
open AtomicMellin (Sites reflect)
open scoped Topology ComplexConjugate
noncomputable section
namespace SectionSix

abbrev Node (n : ℕ → ℕ) := Σ ℓ : ℕ, ZMod (n ℓ) × Bool

def signed (a : Sites 5) (s : Bool) := if s then a else reflect 5 a

def flip {n : ℕ → ℕ} (i : Node n) : Node n := ⟨i.1,i.2.1,!i.2.2⟩

def paired (z : ℂ) (s : Bool) := if s then z else conj z

lemma signed_flip (a : Sites 5) (s : Bool) : signed a (!s) = reflect 5 (signed a s) := by
  cases s <;> simp [signed, reflect]

lemma paired_flip (z : ℂ) (s : Bool) : paired z (!s) = conj (paired z s) := by
  cases s <;> simp [paired]

def agree (d : ℕ) (x y : Sites 5) : Prop := (5:ℤ)^d ∣ x.val - y.val

namespace agree

variable {a b c : Sites 5} {m n : ℕ}

lemma refl (d : ℕ) (x : Sites 5) : agree d x x := by simp [agree]

lemma symm (h : agree n a b) : agree n b a := by
  rw [agree, ← neg_sub, dvd_neg]
  exact h

lemma trans (h : agree n a b) (h' : agree n b c) : agree n a c := by
  unfold agree at *
  simpa only [sub_add_sub_cancel] using dvd_add h h'

lemma weaken (h : agree n a b) (hle : m ≤ n) : agree m a b :=
  (pow_dvd_pow _ hle).trans h

lemma signed_iff (s : Bool) : agree n (signed a s) (signed b s) ↔ agree n a b := by
  cases s
  · change (5:ℤ)^n ∣ -a.val - -b.val ↔ _
    rw [← neg_sub_neg, neg_neg, neg_neg]
    exact ⟨fun h => (show agree n b a from h).symm, fun h => h.symm⟩
  exact Iff.rfl

lemma abs_large {a b : Sites 5} {d : ℕ} (h : agree d a b) (hne : a ≠ b) :
    (5:ℝ)^d ≤ |(a.val:ℝ) - b.val| := by
  have h₀ : a.val - b.val ≠ 0 := sub_ne_zero.mpr (fun he => hne (Subtype.ext he))
  have hd : (5:ℤ)^d ∣ |a.val - b.val| := by
    rcases le_total 0 (a.val-b.val) with hp|hn
    · rw [abs_of_nonneg hp]; exact h
    rw [abs_of_nonpos hn, dvd_neg]; exact h
  have he := Int.le_of_dvd (abs_pos.mpr h₀) hd
  exact_mod_cast he

end agree

/-- These are the geometric site hypotheses needed in Sections 6 and 10.
The digit and magnitude choices of Section 5 enter through this interface. -/
structure Tree where
  n : ℕ → ℕ
  pos : ∀ ℓ, 0 < n ℓ
  site : ∀ ℓ, ZMod (n ℓ) → Sites 5
  H : ℕ → ℕ
  D : ℕ → ℕ
  M : ℕ → ℝ
  parent : ∀ ℓ, ZMod (n (ℓ+1)) → ZMod (n ℓ)
  first : ∀ ℓ, 2 ≤ H ℓ
  range : ∀ ℓ, H ℓ ≤ D ℓ
  gap : ∀ ℓ, D ℓ + 2 ≤ H (ℓ+1) - 1
  distinct : ∀ ℓ (i j : ZMod (n ℓ) × Bool),
    agree (H ℓ - 1) (signed (site ℓ i.1) i.2) (signed (site ℓ j.1) j.2) → i = j
  inherits : ∀ ℓ i, agree (D ℓ) (site (ℓ+1) i) (site ℓ (parent ℓ i))
  leaves : ∀ ℓ i, ¬ agree (D ℓ + 1) (site (ℓ+1) i) (site ℓ (parent ℓ i))
  size : ∀ ℓ i, M ℓ / 10 ≤ |((site ℓ i).val:ℝ)| ∧ |((site ℓ i).val:ℝ)| ≤ 2 * M ℓ
  positive : ∀ ℓ, 0 < M ℓ
  grows : ∀ ℓ, 20 * M ℓ < M (ℓ+1)
  light : ∀ ℓ, 4 * M ℓ < (5:ℝ)^(H ℓ - 1)
  unbounded : Tendsto M atTop atTop

namespace Tree
variable (T : Tree)

instance n_ne (ℓ : ℕ) : NeZero (T.n ℓ) := ⟨(T.pos ℓ).ne'⟩

abbrev Label (ℓ : ℕ) := ZMod (T.n ℓ) × Bool

def anchor (ℓ : ℕ) (i : T.Label ℓ) := signed (T.site ℓ i.1) i.2

def prev (ℓ : ℕ) (i : T.Label (ℓ+1)) : T.Label ℓ := (T.parent ℓ i.1,i.2)

def outer (ℓ : ℕ) (i : T.Label ℓ) (m : Sites 5) : Prop :=
  agree (T.H ℓ - 1) m (T.anchor ℓ i)

def core (ℓ : ℕ) (i : T.Label ℓ) (m : Sites 5) : Prop :=
  agree (T.D ℓ) m (T.anchor ℓ i)

def inner (ℓ : ℕ) (i : T.Label ℓ) (m : Sites 5) : Prop :=
  agree (T.D ℓ + 2) m (T.anchor ℓ i)

lemma outer_unique {ℓ : ℕ} {i j : T.Label ℓ} {m : Sites 5}
    (h : T.outer ℓ i m) (h' : T.outer ℓ j m) : i = j :=
  T.distinct ℓ i j (agree.trans (agree.symm h) h')

lemma core_outer {ℓ : ℕ} {i : T.Label ℓ} {m : Sites 5} (h : T.core ℓ i m) :
    T.outer ℓ i m := agree.weaken h ((Nat.sub_le _ _).trans (T.range _))

lemma inner_outer {ℓ : ℕ} {i : T.Label ℓ} {m : Sites 5} (h : T.inner ℓ i m) :
    T.outer ℓ i m := T.core_outer (agree.weaken h (by omega))

lemma parent_core {ℓ : ℕ} {i : T.Label (ℓ+1)} {m : Sites 5} (h : T.outer (ℓ+1) i m) :
    T.core ℓ (T.prev ℓ i) m :=
  agree.trans (agree.weaken h (by have := T.gap ℓ; omega))
    ((agree.signed_iff i.2).mpr (T.inherits ℓ i.1))

lemma parent_leave {ℓ : ℕ} {i : T.Label (ℓ+1)} {m : Sites 5} (h : T.outer (ℓ+1) i m) :
    ¬ agree (T.D ℓ + 1) m (T.anchor ℓ (T.prev ℓ i)) := by
  intro he
  have hh := agree.trans (agree.symm (agree.weaken h
    (by have := T.gap ℓ; omega : T.D ℓ + 1 ≤ T.H (ℓ+1)-1))) he
  exact T.leaves ℓ i.1 ((agree.signed_iff i.2).mp hh)

/-- A later representative lies in its ancestor's core and leaves at the next digit. -/
theorem ancestor {ℓ k : ℕ} (hk : ℓ < k) {i : T.Label k} {m : Sites 5}
    (h : T.outer k i m) : ∃ j : T.Label ℓ,
    T.core ℓ j m ∧ ¬ agree (T.D ℓ + 1) m (T.anchor ℓ j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hh
    · exact ⟨T.prev ℓ i,T.parent_core h,T.parent_leave h⟩
    exact ih hh (T.core_outer (T.parent_core h))

theorem no_later {ℓ k : ℕ} (hk : ℓ < k) {i : T.Label ℓ} {j : T.Label k} {m : Sites 5}
    (h : T.inner ℓ i m) (h' : T.outer k j m) : False := by
  obtain ⟨r,hr,he⟩ := T.ancestor hk h'
  have hi := T.outer_unique (T.inner_outer h) (T.core_outer hr)
  subst r
  exact he (agree.weaken h (by omega))

def grid : SectionTen.Grid (Node T.n) where
  anchor i := T.anchor i.1 i.2
  level i := T.D i.1 + 2
  pos _ := by omega
  flip := ⟨flip,flip,fun i => by simp [flip],fun i => by simp [flip]⟩
  flip_anchor i := signed_flip _ _
  flip_level _ := rfl
  exclusive := by
    rintro m ⟨ℓ,i⟩ ⟨k,j⟩ hi hj
    change T.inner ℓ i m at hi
    change T.inner k j m at hj
    rcases lt_trichotomy ℓ k with h|h|h
    · exact (T.no_later h hi (T.inner_outer hj)).elim
    · subst k
      rw [T.outer_unique (T.inner_outer hi) (T.inner_outer hj)]
    exact (T.no_later h hj (T.inner_outer hi)).elim

lemma abs_anchor (ℓ : ℕ) (i : T.Label ℓ) :
    |((T.anchor ℓ i).val:ℝ)| = |((T.site ℓ i.1).val:ℝ)| := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [anchor,signed,reflect]

lemma anchor_size (ℓ : ℕ) (i : T.Label ℓ) :
    T.M ℓ / 10 ≤ |((T.anchor ℓ i).val:ℝ)| ∧ |((T.anchor ℓ i).val:ℝ)| ≤ 2*T.M ℓ := by
  rw [T.abs_anchor]
  exact T.size _ _

theorem outer_large {ℓ : ℕ} {i : T.Label ℓ} {m : Sites 5} (h : T.outer ℓ i m) :
    T.M ℓ / 10 ≤ |(m.val:ℝ)| := by
  by_cases h' : m = T.anchor ℓ i
  · rw [h']; exact (T.anchor_size _ _).1
  have hm := agree.abs_large h h'
  have ht := abs_sub (m.val:ℝ) ((T.anchor ℓ i).val:ℝ)
  linarith [(T.anchor_size ℓ i).2,T.light ℓ,T.positive ℓ]

theorem anchor_small {ℓ k : ℕ} (hk : ℓ < k) (i : T.Label ℓ) :
    |((T.anchor ℓ i).val:ℝ)| < T.M k / 10 := by
  have hm : StrictMono T.M := strictMono_nat_of_lt_succ
    (fun l => by linarith [T.positive l,T.grows l])
  have hh := hm.monotone (show ℓ+1 ≤ k from hk)
  linarith [(T.anchor_size ℓ i).2,T.grows ℓ]

def Last (ℓ : ℕ) (i : T.Label ℓ) (m : Sites 5) : Prop :=
  T.outer ℓ i m ∧ ∀ k, ℓ < k → ∀ j : T.Label k, ¬ T.outer k j m

theorem inner_last {ℓ : ℕ} {i : T.Label ℓ} {m : Sites 5} (h : T.inner ℓ i m) :
    T.Last ℓ i m :=
  ⟨T.inner_outer h, fun _ hk _ hh => T.no_later hk h hh⟩

theorem last_unique {ℓ k : ℕ} {i : T.Label ℓ} {j : T.Label k} {m : Sites 5}
    (hi : T.Last ℓ i m) (hj : T.Last k j m) :
    (⟨ℓ,i⟩ : Node T.n) = ⟨k,j⟩ := by
  rcases lt_trichotomy ℓ k with h|h|h
  · exact (hi.2 k h j hj.1).elim
  · subst k
    rw [T.outer_unique hi.1 hj.1]
  exact (hj.2 ℓ h i hi.1).elim

theorem eventually_small (m : Sites 5) : ∃ L, ∀ k, L ≤ k → |(m.val:ℝ)| < T.M k / 10 := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (T.unbounded.eventually
    (eventually_gt_atTop (10*|(m.val:ℝ)|)))
  exact ⟨L,fun k hk => by linarith [hL k hk]⟩

/-- Every integer belongs to a unique last class, or to no class. -/
theorem classify (m : Sites 5) :
    (∀ ℓ i, ¬ T.outer ℓ i m) ∨ ∃ ℓ i, T.Last ℓ i m := by
  classical
  by_cases h : ∃ ℓ i, T.outer ℓ i m
  · obtain ⟨ℓ,i,hi⟩ := h
    obtain ⟨L,hL⟩ := T.eventually_small m
    let P (k : ℕ) := ∃ j, T.outer k j m
    have hb : ∀ k, P k → k ≤ L := by
      rintro k ⟨j,hj⟩
      exact le_of_not_gt (fun hk => (hL k hk.le).not_ge (T.outer_large hj))
    obtain ⟨j,hj⟩ := Nat.findGreatest_spec (P:=P) (hb ℓ ⟨i,hi⟩) ⟨i,hi⟩
    right
    exact ⟨_,j,hj, fun k hk i' hi' =>
      Nat.findGreatest_is_greatest hk (hb k ⟨i',hi'⟩) ⟨i',hi'⟩⟩
  exact Or.inl (fun ℓ i hi => h ⟨ℓ,i,hi⟩)

#print axioms ancestor
#print axioms grid
#print axioms inner_last
#print axioms classify
end Tree
end SectionSix
