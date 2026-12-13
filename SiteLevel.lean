import SiteSeparation

/-!
# A grid and its lifts

Each child differs from its parent by a multiple of 5^D with nonzero
last digit. The residue of a child determines its signed parent.
The two siblings have different last digits, proving injectivity.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


/-- A grid at a fixed depth, including the fourth moment condition
from the first level where clipping is used. -/
structure Level (ℓ : ℕ) where
  site : ZMod (S.n ℓ) → Sites 5
  near : ∀ i, S.Near ℓ i (site i).val
  inj : Function.Injective (fun i : ZMod (S.n ℓ) × Bool => signed (site i.1) i.2)
  sparse : 3 ≤ ℓ → energy (fun i => (site i).val) ≤ 4*(S.n ℓ)^2

variable {S} {ℓ : ℕ}

lemma Level.size (A : S.Level ℓ) (i : ZMod (S.n ℓ)) :
    S.M ℓ / 6 ≤ |((A.site i).val:ℝ)| ∧ |((A.site i).val:ℝ)| ≤ 3*S.M ℓ/2 :=
  S.size (A.near i)

lemma Level.upper (A : S.Level ℓ) (i : ZMod (S.n ℓ)) :
    |((A.site i).val:ℝ)| ≤ 2*S.M ℓ := by linarith [(A.size i).2,S.M_pos ℓ]

lemma Level.distinct (A : S.Level ℓ) (i j : ZMod (S.n ℓ) × Bool)
    (hh : agree (S.H ℓ-1) (signed (A.site i.1) i.2) (signed (A.site j.1) j.2)) : i = j := by
  apply A.inj
  exact S.same_of_agree (by rw [signed_abs]; exact A.upper _)
    (by rw [signed_abs]; exact A.upper _) hh

/-- Inheritance at D, followed by departure at D+1. -/
structure Lift (A : S.Level ℓ) (B : S.Level (ℓ+1)) : Prop where
  inherits : ∀ i, agree (S.D ℓ) (B.site i) (A.site (S.parent ℓ i))
  leaves : ∀ i, ¬ agree (S.D ℓ+1) (B.site i) (A.site (S.parent ℓ i))

namespace Level

variable (A : S.Level ℓ)

lemma period_unit : (5:ℤ) ∣ 5^S.D ℓ := by
  have hd := (S.H_first ℓ).trans (S.H_range ℓ)
  exact dvd_pow_self _ (by omega)

def child (i : ZMod (S.n (ℓ+1))) (z : ZMod S.L) : Sites 5 :=
  ⟨S.raw (ℓ+1) i (A.site (S.parent ℓ i)).val z, by
    intro hh
    have hp : (5:ℤ) ∣ (5:ℤ)^S.D ℓ * S.digit (ℓ+1) i z :=
      dvd_mul_of_dvd_left period_unit _
    exact (A.site _).property ((dvd_add_left hp).mp hh)⟩

lemma child_val (i : ZMod (S.n (ℓ+1))) (z : ZMod S.L) :
    (A.child i z).val = (A.site (S.parent ℓ i)).val + 5^S.D ℓ * S.digit (ℓ+1) i z := rfl

lemma child_inherits (i : ZMod (S.n (ℓ+1))) (z : ZMod S.L) :
    agree (S.D ℓ) (A.child i z) (A.site (S.parent ℓ i)) := by
  rw [agree,child_val,add_sub_cancel_left]
  exact dvd_mul_right _ _

lemma child_leaves (i : ZMod (S.n (ℓ+1))) (z : ZMod S.L) :
    ¬ agree (S.D ℓ + 1) (A.child i z) (A.site (S.parent ℓ i)) := by
  rw [agree,child_val,add_sub_cancel_left,pow_succ,
    mul_dvd_mul_iff_left (by positivity : (5:ℤ)^S.D ℓ ≠ 0)]
  exact S.digit_unit _ _ _

lemma child_near (i : ZMod (S.n (ℓ+1))) (z : ZMod S.L) :
    S.Near (ℓ+1) i (A.child i z).val := by
  apply S.raw_near
  exact (A.upper _).trans (by change 2*S.M ℓ ≤ (5:ℝ)^S.D ℓ; linarith [S.small_parent ℓ,S.M_pos ℓ])

lemma child_inj (w : ZMod (S.n (ℓ+1)) → ZMod S.L) :
    Function.Injective (fun i : ZMod (S.n (ℓ+1)) × Bool => signed (A.child i.1 (w i.1)) i.2) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  change signed (A.child i (w i)) s = signed (A.child j (w j)) t at h
  have hh := (agree.signed_iff s).mpr (A.child_inherits i (w i))
  have hj := (agree.signed_iff t).mpr (A.child_inherits j (w j))
  rw [h] at hh
  have hpar := A.distinct (S.parent ℓ i,s) (S.parent ℓ j,t)
    ((hh.symm.trans hj).weaken ((Nat.sub_le _ _).trans (S.H_range ℓ)))
  obtain ⟨hp,hs⟩ := Prod.mk.inj hpar
  subst t
  have he : (A.child i (w i)).val = (A.child j (w j)).val := by
    have hv := congrArg Subtype.val h
    cases s
    · exact neg_injective hv
    · exact hv
  rw [child_val,child_val,hp] at he
  have hbit := S.digit_bit (mul_left_cancel₀
    (by positivity : (5:ℤ)^S.D ℓ ≠ 0) (add_left_cancel he))
  exact Prod.ext (S.parent_eq hp hbit) rfl

/-- A relation in the lifted grid reduces to an ordinary integer
equality on the parent grid, using the size bound. -/
lemma parent_relation (w : ZMod (S.n (ℓ+1)) → ZMod S.L)
    (p : Quad (ZMod (S.n (ℓ+1))))
    (h : addsUp (fun i => (A.child i (w i)).val) p) :
    addsUp ((fun i => (A.site i).val) ∘ S.parent ℓ) p := by
  rcases p with ⟨r,s,u,v⟩
  let a (i : ZMod (S.n (ℓ+1))) := (A.site (S.parent ℓ i)).val
  let b (i : ZMod (S.n (ℓ+1))) := (A.child i (w i)).val
  have hd (i : ZMod (S.n (ℓ+1))) : (5:ℤ)^S.D ℓ ∣ b i - a i :=
    A.child_inherits i (w i)
  have he : (5:ℤ)^S.D ℓ ∣ a r+a s - (a u+a v) := by
    have h' : b r + b s = b u + b v := h
    have hh := dvd_sub (dvd_add (hd u) (hd v)) (dvd_add (hd r) (hd s))
    exact (show b u - a u + (b v - a v) - (b r - a r + (b s - a s)) =
      a r+a s-(a u+a v) by omega) ▸ hh
  change a r + a s = a u + a v
  by_contra hne
  have hle := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ((dvd_abs _ _).mpr he)
  have hreal : (5:ℝ)^S.D ℓ ≤ |(a r:ℝ)+a s-(a u+a v)| := by exact_mod_cast hle
  have hb (i : ZMod (S.n (ℓ+1))) : -(2*S.M ℓ) ≤ (a i:ℝ) ∧ (a i:ℝ) ≤ 2*S.M ℓ :=
    abs_le.mp (A.upper _)
  have hl : |(a r:ℝ)+a s-(a u+a v)| < (5:ℝ)^S.D ℓ := by
    have hx := S.small_parent ℓ
    have hm := S.M_pos ℓ
    exact abs_lt.mpr ⟨by linarith [hb r,hb s,hb u,hb v],by linarith [hb r,hb s,hb u,hb v]⟩
  exact not_lt.mpr hreal hl

end Level
end SectionFive.Scale

