import SiteTree

/-!
# Exact prescribed values from localized density layers

The density changes at level ℓ sum to the desired increment on every
ancestor's core. All later changes vanish at that site by size. The
proof computes the actual measure's rate at each site by telescoping.
-/
open Set Real Complex Filter MeasureTheory
open UnitHaar UnitDensity SectionSix
open AtomicMellin (Sites padicZ displacement rho step step_pos uniformValue uniformValue_pos)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionSix.Tree

abbrev Target (T : Tree) := ∀ ℓ, ZMod (T.n ℓ) → ℂ

variable {T : Tree} {J : ℝ} {h : T.Target} {f : ℕ → Layer}

def signedValue (T : Tree) (h : T.Target) (ℓ : ℕ) (i : T.Label ℓ) :=
  paired (h ℓ i.1) i.2

def previous (T : Tree) (h : T.Target) : (ℓ : ℕ) → T.Label ℓ → ℂ
  | 0,_ => 0
  | ℓ+1,i => T.signedValue h ℓ (T.prev ℓ i)

def targetRate (J : ℝ) (z : ℂ) :=
  (uniformValue 5 J : ℂ) * cexp (step 5 J * z)

def changeAt (T : Tree) (J : ℝ) (h : T.Target) (ℓ : ℕ) (i : T.Label ℓ) :=
  targetRate J (T.signedValue h ℓ i) - targetRate J (T.previous h ℓ i)

def Branch (T : Tree) (J : ℝ) (h : T.Target) : Prop :=
  ∀ ℓ r, |step 5 J * (h ℓ r).im| < π

/-- Every layer must realize the prescribed increment on its core
and vanish below its frequency cutoff. -/
structure Realization (T : Tree) (J : ℝ) (h : T.Target) (f : ℕ → Layer) : Prop where
  positive : 0 < J
  valid : Valid f
  branch : T.Branch J h
  core : ∀ ℓ i m, T.core ℓ i m → increment J m (f ℓ) = T.changeAt J h ℓ i
  small : ∀ ℓ m, |(m.val:ℝ)| < T.M ℓ / 10 → increment J m (f ℓ) = 0

lemma signedValue_flip (T : Tree) (h : T.Target) (ℓ : ℕ) (i : T.Label ℓ) :
    T.signedValue h ℓ (i.1,!i.2) = conj (T.signedValue h ℓ i) := paired_flip _ _

lemma previous_flip (T : Tree) (h : T.Target) (ℓ : ℕ) (i : T.Label ℓ) :
    T.previous h ℓ (i.1,!i.2) = conj (T.previous h ℓ i) := by
  cases ℓ with
  | zero => simp [previous]
  | succ ℓ => exact paired_flip _ _

lemma targetRate_conj (J : ℝ) (z : ℂ) : targetRate J (conj z) = conj (targetRate J z) := by
  rw [targetRate, targetRate, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal]

lemma changeAt_flip (T : Tree) (J : ℝ) (h : T.Target) (ℓ : ℕ) (i : T.Label ℓ) :
    T.changeAt J h ℓ (i.1,!i.2) = conj (T.changeAt J h ℓ i) := by
  rw [changeAt, T.signedValue_flip, T.previous_flip, targetRate_conj, targetRate_conj,
    changeAt, map_sub]

lemma Branch.signed (hb : T.Branch J h) (ℓ : ℕ) (i : T.Label ℓ) :
    |((step 5 J : ℂ) * T.signedValue h ℓ i).im| < π := by
  rcases i with ⟨r,b⟩
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  cases b <;> simpa [signedValue,paired] using hb ℓ r

lemma displacement_of_rate (hJ : 0 < J) {Z : Sites 5 → ℂ} {m : Sites 5} {z : ℂ}
    (he : Z m = targetRate J z) (hb : |((step 5 J:ℂ) * z).im| < π) :
    displacement Z J m = z := by
  have hu := Complex.ofReal_ne_zero.mpr (uniformValue_pos (b:=5) (by decide) hJ).ne'
  have hp := Complex.ofReal_ne_zero.mpr (step_pos (b:=5) (by decide) hJ).ne'
  rw [displacement, he, targetRate, mul_div_cancel_left₀ _ hu,
    Complex.log_exp (abs_lt.mp hb).1 (abs_lt.mp hb).2.le, inv_mul_cancel_left₀ hp]

namespace Realization
variable (a : T.Realization J h f)
include a

theorem prior_sum (ℓ : ℕ) (i : T.Label ℓ) (m : Sites 5) (hm : T.outer ℓ i m) :
    (uniformValue 5 J : ℂ) + ∑ k ∈ Finset.range ℓ, increment J m (f k) =
      targetRate J (T.previous h ℓ i) := by
  induction ℓ with
  | zero => simp [previous,targetRate]
  | succ ℓ ih =>
    have hh := T.parent_core hm
    rw [Finset.sum_range_succ, ← add_assoc, ih _ (T.core_outer hh), a.core _ _ _ hh,
      changeAt, previous]
    ring

theorem core_prefix (ℓ : ℕ) (i : T.Label ℓ) (m : Sites 5) (hm : T.core ℓ i m) :
    (uniformValue 5 J : ℂ) + ∑ k ∈ Finset.range (ℓ+1), increment J m (f k) =
      targetRate J (T.signedValue h ℓ i) := by
  rw [Finset.sum_range_succ, ← add_assoc, a.prior_sum ℓ i m (T.core_outer hm), a.core ℓ i m hm,
    changeAt]
  ring

theorem at_site (ℓ : ℕ) (i : T.Label ℓ) :
    padicZ (law f) J (T.anchor ℓ i) = targetRate J (T.signedValue h ℓ i) := by
  rw [a.valid.rate_series a.positive, ← a.core_prefix ℓ i (T.anchor ℓ i) (agree.refl _ _)]
  congr 1
  exact tsum_eq_sum (fun k hk => a.small k _ (T.anchor_small (by simpa using hk) i))

/-- The principal logarithm has the prescribed displacement on both signed branches. -/
theorem displacement_at (ℓ : ℕ) (i : T.Label ℓ) :
    displacement (padicZ (law f) J) J (T.anchor ℓ i) = T.signedValue h ℓ i :=
  displacement_of_rate a.positive (a.at_site ℓ i) (a.branch.signed ℓ i)

theorem prescribed (ℓ : ℕ) (r : ZMod (T.n ℓ)) :
    displacement (padicZ (law f) J) J (T.site ℓ r) = h ℓ r :=
  a.displacement_at ℓ (r,true)

theorem nonreal (ℓ : ℕ) (r : ZMod (T.n ℓ)) (hn : (h ℓ r).im ≠ 0) :
    (padicZ (law f) J (T.site ℓ r)).im ≠ 0 := by
  have he : padicZ (law f) J (T.site ℓ r) = targetRate J (h ℓ r) := a.at_site ℓ (r,true)
  rw [he,targetRate, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,zero_mul,add_zero,
    Complex.exp_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,zero_mul,add_zero]
  exact mul_ne_zero (uniformValue_pos (by decide) a.positive).ne'
    (mul_ne_zero (Real.exp_pos _).ne' (ReturnBridge.sin_nonzero
      (mul_ne_zero (step_pos (by decide) a.positive).ne' hn) (a.branch ℓ r)))

theorem eventually_zero (m : Sites 5) : ∃ L, ∀ k, L ≤ k → increment J m (f k) = 0 := by
  obtain ⟨L,hL⟩ := T.eventually_small m
  exact ⟨L,fun k hk => a.small k m (hL k hk)⟩

theorem rate_last (ℓ : ℕ) (i : T.Label ℓ) (m : Sites 5) (hm : T.outer ℓ i m) :
    padicZ (law f) J m = targetRate J (T.previous h ℓ i) + increment J m (f ℓ) +
      ∑' k, increment J m (f (k+(ℓ+1))) := by
  obtain ⟨L,hL⟩ := a.eventually_zero m
  have hs : Summable (fun k => increment J m (f k)) :=
    summable_of_ne_finset_zero (s := Finset.range L) (fun k hk => hL k (by simpa using hk))
  rw [a.valid.rate_series a.positive, ← hs.sum_add_tsum_nat_add (ℓ+1),
    Finset.sum_range_succ, ← add_assoc, ← add_assoc, a.prior_sum ℓ i m hm]

theorem small_rate (m : Sites 5) (hm : |(m.val:ℝ)| < T.M 0 / 10) :
    padicZ (law f) J m = uniformValue 5 J := by
  have hs (ℓ : ℕ) : increment J m (f ℓ) = 0 := by
    have ht : StrictMono T.M := strictMono_nat_of_lt_succ
      (fun l => by linarith [T.positive l,T.grows l])
    exact a.small ℓ m (by linarith [ht.monotone (Nat.zero_le ℓ)])
  simp [a.valid.rate_series a.positive, hs]

theorem small_displacement (m : Sites 5) (hm : |(m.val:ℝ)| < T.M 0 / 10) :
    displacement (padicZ (law f) J) J m = 0 := by
  exact displacement_of_rate a.positive (by simpa [targetRate] using a.small_rate m hm)
    (by simpa using Real.pi_pos)
end Realization

variable {X : Type*} [TopologicalSpace X]

theorem continuity {H : X → T.Target} {F : X → ℕ → Layer}
    (hv : ∀ x, T.Realization J (H x) (F x)) (hJ : 0 < J)
    (hc : ∀ m k, Continuous (fun x => increment J m (F x k))) (m : Sites 5) :
    Continuous (fun x => padicZ (law (F x)) J m) := by
  refine finite_dependence hJ (fun x => (hv x).valid) hc ?_ m
  intro y
  obtain ⟨L,hL⟩ := T.eventually_small y
  exact ⟨L,fun x k hk => (hv x).small k y (hL k hk)⟩

#print axioms Realization.prior_sum
#print axioms Realization.prescribed
#print axioms Realization.nonreal
#print axioms Realization.rate_last
#print axioms continuity
end SectionSix.Tree
