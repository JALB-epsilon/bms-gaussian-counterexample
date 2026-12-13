import SiteRealization

/-!
# Sparse base-5 blocks for the first three density layers

A word of length j records one zero or one signed site in each frequency
block. The encoding puts the newest block in the units position. The
separation estimate below counts all cross terms of the product, including
those with several nonzero digits.
-/

open Set Real Complex Filter MeasureTheory
open UnitHaar UnitDensity SectionSix
open AtomicMellin (Sites reflect)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace RieszDigits
variable {ι : Type*}

abbrev Word (ι : Type*) (n : ℕ) := Fin n → Option ι

def number (a : ι → Sites 5) : Option ι → ℤ
  | none => 0
  | some i => (a i).val

def multiplier (A : ι → ℂ) : Option ι → ℂ
  | none => 1
  | some i => -A i

def code (e : ℕ) (a : ι → Sites 5) : {n : ℕ} → Word ι n → ℤ
  | 0, _ => 0
  | _+1, w => number a (w 0) + (5:ℤ)^e * code e a (Fin.tail w)

def coeff (A : ι → ℂ) : {n : ℕ} → Word ι n → ℂ
  | 0, _ => 1
  | _+1, w => multiplier A (w 0) * coeff A (Fin.tail w)

def blank (ι : Type*) (n : ℕ) : Word ι n := fun _ => none

@[simp] lemma code_blank (e : ℕ) (a : ι → Sites 5) (n : ℕ) : code e a (blank ι n) = 0 := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [code, show Fin.tail (blank ι (n+1)) = blank ι n from rfl, h]
    simp [blank,number]

@[simp] lemma coeff_blank (A : ι → ℂ) (n : ℕ) : coeff A (blank ι n) = 1 := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [coeff, show Fin.tail (blank ι (n+1)) = blank ι n from rfl, h]
    simp [blank,multiplier]

lemma word_ext {n : ℕ} {u v : Word ι (n+1)} (h : u 0 = v 0) (ht : Fin.tail u = Fin.tail v) :
    u = v := by
  funext i
  cases i using Fin.cases with
  | zero => exact h
  | succ k => exact congrFun ht k

lemma coeff_le_one {A : ι → ℂ} (hA : ∀ i, ‖A i‖ ≤ 1) {n : ℕ} (w : Word ι n) :
    ‖coeff A w‖ ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff,norm_mul]
    have h : ‖multiplier A (w 0)‖ ≤ 1 := by
      cases w 0 with
      | none => simp [multiplier]
      | some i => simpa [multiplier] using hA i
    exact mul_le_one₀ h (norm_nonneg _) (ih _)

lemma coeff_le {A : ι → ℂ} {R : ℝ} (hA : ∀ i, ‖A i‖ ≤ R) (hR : R ≤ 1)
    {n : ℕ} (w : Word ι n) (hw : w ≠ blank ι n) : ‖coeff A w‖ ≤ R := by
  induction n with
  | zero => exact (hw (Subsingleton.elim _ _)).elim
  | succ n ih =>
    rw [coeff,norm_mul]
    cases h : w 0 with
    | none =>
      have ht : Fin.tail w ≠ blank ι n := fun he => hw (word_ext h he)
      simpa [multiplier] using ih _ ht
    | some i =>
      refine (mul_le_of_le_one_right (norm_nonneg _)
        (coeff_le_one (fun i => (hA i).trans hR) _)).trans ?_
      simpa [multiplier] using hA i

/-- M denotes the magnitude scale, d the minimum separation between different
digits including zero, and H−1 the exponent of the outer congruence. -/
structure Blocks (a : ι → Sites 5) (M d : ℝ) (H e : ℕ) : Prop where
  positive : 0 < M
  depth : 2 ≤ H
  width : 0 < e
  room : 4*M < (5:ℝ)^(H-1)
  size : ∀ i, M/10 ≤ |((a i).val:ℝ)| ∧ |((a i).val:ℝ)| ≤ 3*M/2
  separated : ∀ i j, i ≠ j → d ≤ |((a i).val:ℝ) - (a j).val|
  resolution : 0 < d ∧ d ≤ M/10
  radix : 5*M ≤ (5:ℝ)^e * d

variable {a : ι → Sites 5} {M d : ℝ} {H e : ℕ}

def frequency (e : ℕ) (a : ι → Sites 5) {n : ℕ} (p : ι × Word ι n) : ℤ :=
  (a p.1).val + (5:ℤ)^e * code e a p.2

def depthAt (H e n : ℕ) := H-1 + n*e

namespace Blocks

variable (b : Blocks a M d H e)
include b

lemma digit_size (j : Option ι) : |(number a j:ℝ)| ≤ 3*M/2 := by
  cases j with
  | none => simp [number]; linarith [b.positive]
  | some i => exact (b.size i).2

lemma digit_separated (i j : Option ι) (h : i ≠ j) :
    d ≤ |(number a i:ℝ) - (number a j:ℝ)| := by
  cases i <;> cases j
  · contradiction
  · simpa [number] using b.resolution.2.trans (b.size _).1
  · simpa [number] using b.resolution.2.trans (b.size _).1
  exact b.separated _ _ (fun he => h (congrArg some he))

lemma base_large : 5 ≤ (5:ℝ)^e := le_self_pow₀ (by norm_num) b.width.ne'

lemma code_size {n : ℕ} (w : Word ι (n+1)) :
    |(code e a w:ℝ)| + M/2 ≤ 2*M*((5:ℝ)^e)^n := by
  induction n with
  | zero =>
    rw [code,code]
    simp only [mul_zero,add_zero,pow_zero,mul_one]
    linarith [b.digit_size (w 0),b.positive]
  | succ n ih =>
    rw [code, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < (5:ℝ)^e), pow_succ]
    have ht := mul_le_mul_of_nonneg_left (ih (Fin.tail w)) (by positivity : 0 ≤ (5:ℝ)^e)
    have hu := mul_le_mul_of_nonneg_left b.base_large b.positive.le
    linarith [b.digit_size (w 0),b.positive]

lemma code_separated {n : ℕ} (u v : Word ι n) (h : u ≠ v) :
    d ≤ |(code e a u:ℝ) - (code e a v:ℝ)| := by
  induction n with
  | zero => exact (h (Subsingleton.elim _ _)).elim
  | succ n ih =>
    rw [code, code]
    push_cast
    by_cases ht : Fin.tail u = Fin.tail v
    · rw [ht, add_sub_add_right_eq_sub]
      exact b.digit_separated _ _ (fun he => h (word_ext he ht))
    have hn := mul_le_mul_of_nonneg_left (ih _ _ ht) (by positivity : 0 ≤ (5:ℝ)^e)
    have h₁ := b.digit_size (u 0)
    have h₂ := b.digit_size (v 0)
    have hu := abs_sub (number a (u 0):ℝ) (number a (v 0):ℝ)
    rw [add_sub_add_comm, ← mul_sub]
    have hd := abs_add_le (↑(number a (u 0)) - ↑(number a (v 0)) +
      (5:ℝ)^e * (↑(code e a (Fin.tail u)) - ↑(code e a (Fin.tail v))))
      (-(↑(number a (u 0)) - ↑(number a (v 0))))
    rw [add_right_comm, add_neg_cancel, zero_add, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < (5:ℝ)^e)] at hd
    linarith [b.radix,b.resolution.2,b.positive]

omit b in
lemma frequency_code {n : ℕ} (p : ι × Word ι n) :
    frequency e a p = code e a (Fin.cons (some p.1) p.2 : Word ι (n+1)) := by
  rw [code, Fin.cons_zero, Fin.tail_cons]
  rfl

lemma frequency_separated {n : ℕ} (p q : ι × Word ι n) (h : p ≠ q) :
    d ≤ |(frequency e a p:ℝ) - frequency e a q| := by
  rw [frequency_code,frequency_code]
  apply b.code_separated
  intro he
  have he₀ := congrFun he 0
  rw [Fin.cons_zero,Fin.cons_zero] at he₀
  exact h (Prod.ext (Option.some.inj he₀) (by
    simpa using congrArg (Fin.tail (α:=fun _ => Option ι)) he))

lemma frequency_size {n : ℕ} (p : ι × Word ι n) :
    |(frequency e a p:ℝ)| ≤ 2*M*((5:ℝ)^e)^n := by
  rw [frequency_code]
  exact le_trans (le_add_of_nonneg_right (by linarith [b.positive])) (b.code_size _)

lemma frequency_large {n : ℕ} (p : ι × Word ι n) : M/10 ≤ |(frequency e a p:ℝ)| := by
  by_cases hp : p.2 = blank ι n
  · simpa [frequency,hp] using (b.size p.1).1
  have he := b.code_separated _ _ hp
  simp only [code_blank, Int.cast_zero,sub_zero] at he
  have hu := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (5:ℝ)^e)
  have ha := abs_sub (frequency e a p:ℝ) ((a p.1).val:ℝ)
  have he' : (frequency e a p:ℝ) - (a p.1).val = (5:ℝ)^e * (code e a p.2:ℝ) := by
    rw [frequency]; push_cast; ring
  rw [he',abs_mul,abs_of_pos (by positivity : (0:ℝ)<5^e)] at ha
  linarith [b.radix,(b.size p.1).2,b.positive]

lemma frequency_unit {n : ℕ} (p : ι × Word ι n) : ¬ 5 ∣ frequency e a p := by
  have hd := (dvd_pow_self (5:ℤ) b.width.ne').trans (dvd_mul_right _ (code e a p.2))
  rw [frequency,dvd_add_left hd]
  exact (a p.1).property

def unit {n : ℕ} (p : ι × Word ι n) : Sites 5 := ⟨frequency e a p,b.frequency_unit p⟩

lemma unit_blank (n : ℕ) (i : ι) : b.unit (n:=n) (i,blank ι n) = a i := by
  apply Subtype.ext
  simp [unit,frequency]

lemma room_at (n : ℕ) : 4*M*((5:ℝ)^e)^n < (5:ℝ)^(depthAt H e n) := by
  rw [depthAt,pow_add,mul_comm n e,pow_mul]
  exact mul_lt_mul_of_pos_right b.room (by positivity)

/-- Different words give distinct residues even one digit below the current depth. -/
theorem unique {n : ℕ} {p q : ι × Word ι n}
    (he : agree (depthAt H e n) (b.unit p) (b.unit q)) : p = q := by
  by_contra h
  have hf := b.frequency_separated p q h
  have hn : b.unit p ≠ b.unit q := by
    intro hu
    have hq : frequency e a p = frequency e a q := congrArg Subtype.val hu
    rw [hq,sub_self,abs_zero] at hf
    exact b.resolution.1.not_ge hf
  have hl : (5:ℝ)^(depthAt H e n) ≤ |(frequency e a p:ℝ) - frequency e a q| :=
    agree.abs_large he hn
  linarith [b.frequency_size p,b.frequency_size q,abs_sub (frequency e a p:ℝ)
    (frequency e a q:ℝ),b.room_at n]

theorem isolated {n : ℕ} (p : ι × Word ι n) (m : Sites 5) (hm : |(m.val:ℝ)| < M/10) :
    ¬ agree (depthAt H e n) m (b.unit p) := by
  intro h
  have hn : m ≠ b.unit p := by
    intro hh
    have he : m.val = frequency e a p := congrArg Subtype.val hh
    rw [he] at hm
    exact hm.not_ge (b.frequency_large p)
  have hl : (5:ℝ)^(depthAt H e n) ≤ |(m.val:ℝ) - frequency e a p| := agree.abs_large h hn
  have he := one_le_pow₀ (show (1:ℝ) ≤ 5^e by linarith [b.base_large]) (n:=n)
  have ht := le_mul_of_one_le_right b.positive.le he
  linarith [b.frequency_size p,b.room_at n,abs_sub (m.val:ℝ) (frequency e a p:ℝ),b.positive]

end Blocks
#print axioms Blocks.frequency_large
#print axioms Blocks.unique
#print axioms Blocks.isolated
end RieszDigits
