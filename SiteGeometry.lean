import SiteSamples
import SiteRelations

/-!
# Integer candidate digits and their approximation

Take N^10 consecutive choices in each prescribed congruence class.
The two children use residues 1 and 2 modulo five. Both are nonzero,
and siblings are distinct for every choice. The error is smaller than
Mℓ/N^301, including the contribution of the parent.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


def L := S.N^10
lemma L_pos : 0 < S.L := pow_pos S.Npos _
instance L_ne : NeZero S.L := ⟨S.L_pos.ne'⟩

def frac (ℓ : ℕ) (i : ZMod (S.n ℓ)) := (5:ℝ)^(-S.x ℓ i)
def target (ℓ : ℕ) (i : ZMod (S.n ℓ)) := S.M ℓ * S.frac ℓ i
def unitTarget (ℓ : ℕ) (i : ZMod (S.n ℓ)) := (5:ℝ)^S.d * S.frac ℓ i

lemma frac_bound (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    1/5 ≤ S.frac ℓ i ∧ S.frac ℓ i ≤ 1 := by
  unfold frac
  constructor
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5)
      (neg_le_neg (S.x_lt ℓ i).le)
    simpa only [Real.rpow_neg_one,one_div] using h
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_nonpos.mpr (S.x_nonneg ℓ i))).trans_eq (Real.rpow_zero _)

lemma target_split (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    S.target ℓ i = 5^S.depth ℓ * S.unitTarget ℓ i := by
  rw [target,M,pow_add,unitTarget,mul_assoc]

/-- Relative sampling error on each candidate, before normalization
by the varying target magnitude. -/
def Near (ℓ : ℕ) (i : ZMod (S.n ℓ)) (m : ℤ) : Prop :=
  |(|(m:ℝ)| - S.target ℓ i)| ≤ S.M ℓ / (S.N:ℝ)^301

lemma tol (ℓ : ℕ) : S.M ℓ / (S.N:ℝ)^301 ≤ S.M ℓ / (1000*S.N) := by
  have hp := S.real_pos
  apply div_le_div_of_nonneg_left (S.M_pos ℓ).le (by positivity)
  have ht : 1000 ≤ (S.N:ℝ)^300 := by
    refine le_trans (b := (S.N:ℝ)^2) (by nlinarith [S.real_large]) ?_
    exact pow_le_pow_right₀ (by linarith [S.real_large]) (by decide)
  rw [show (S.N:ℝ)^301 = (S.N:ℝ)^300 * S.N from pow_succ _ 300]
  exact mul_le_mul_of_nonneg_right ht hp.le

lemma size {ℓ : ℕ} {i : ZMod (S.n ℓ)} {m : ℤ} (h : S.Near ℓ i m) :
    S.M ℓ/6 ≤ |(m:ℝ)| ∧ |(m:ℝ)| ≤ 3*S.M ℓ/2 := by
  have hM := S.M_pos ℓ
  have ht : S.M ℓ / (1000*S.N) ≤ S.M ℓ / 1000 :=
    div_le_div_of_nonneg_left hM.le (by norm_num) (by linarith [S.real_large])
  have he := abs_le.mp (h.trans ((S.tol ℓ).trans ht))
  have h1 := mul_le_mul_of_nonneg_left (S.frac_bound ℓ i).1 hM.le
  have h2 := mul_le_mul_of_nonneg_left (S.frac_bound ℓ i).2 hM.le
  unfold target at he
  constructor <;> linarith

lemma relative {ℓ : ℕ} {i : ZMod (S.n ℓ)} {m : ℤ} (h : S.Near ℓ i m) :
    |(|(m:ℝ)| / S.target ℓ i - 1)| ≤ 1 / (S.N:ℝ)^300 := by
  have hM := S.M_pos ℓ
  have hp := S.real_pos
  have hf := (S.frac_bound ℓ i).1
  have ht : 0 < S.target ℓ i := mul_pos hM (by linarith)
  rw [div_sub_one ht.ne', abs_div, abs_of_pos ht]
  apply (div_le_div_of_nonneg_right h ht.le).trans
  rw [show (S.N:ℝ)^301 = (S.N:ℝ)^300 * S.N from pow_succ _ 300,
    target]
  field_simp
  nlinarith [S.real_large]

/-- Candidate digit with a prescribed last digit and free high part. -/
def digit (ℓ : ℕ) (i : ZMod (S.n ℓ)) (z : ZMod S.L) : ℤ :=
  5*(⌊S.unitTarget ℓ i / 5⌋ + (z.val:ℤ)) + 1 + ((i.val%2:ℕ):ℤ)

lemma digit_unit (ℓ : ℕ) (i : ZMod (S.n ℓ)) (z : ZMod S.L) :
    ¬ (5:ℤ) ∣ S.digit ℓ i z := by
  unfold digit
  omega

lemma digit_injective (ℓ : ℕ) (i : ZMod (S.n ℓ)) : Function.Injective (S.digit ℓ i) := by
  intro z w h
  unfold digit at h
  exact ZMod.val_injective _ (by omega)

lemma digit_bit {ℓ : ℕ} {i j : ZMod (S.n ℓ)} {z w : ZMod S.L}
    (h : S.digit ℓ i z = S.digit ℓ j w) : i.val%2 = j.val%2 := by
  unfold digit at h
  omega

lemma digit_error (ℓ : ℕ) (i : ZMod (S.n ℓ)) (z : ZMod S.L) :
    |(S.digit ℓ i z:ℝ) - S.unitTarget ℓ i| ≤ 9*S.L := by
  have hz : (z.val:ℝ) < S.L := by exact_mod_cast z.val_lt
  have hb : (↑(i.val%2):ℝ) ≤ 1 := by exact_mod_cast (by omega : i.val%2 ≤ 1)
  have hl : (1:ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have h1 := Int.floor_le (S.unitTarget ℓ i / 5)
  have h2 := Int.lt_floor_add_one (S.unitTarget ℓ i / 5)
  have h3 := Nat.cast_nonneg (α := ℝ) z.val
  have h4 := Nat.cast_nonneg (α := ℝ) (i.val%2)
  unfold digit
  push_cast only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma digit_room : 10*(S.L:ℝ) ≤ (5:ℝ)^S.d / (S.N:ℝ)^301 := by
  have hp := S.real_pos
  rw [le_div_iff₀ (by positivity),L,Nat.cast_pow]
  calc
    _ ≤ (S.N:ℝ)*(S.N:ℝ)^10*(S.N:ℝ)^301 := by
      gcongr
      linarith [S.real_large]
    _ = (S.N:ℝ)^312 := by ring
    _ ≤ (S.N:ℝ)^2000 := pow_le_pow_right₀ (by linarith [S.real_large]) (by decide)
    _ ≤ _ := S.d_power.1

lemma digit_bound (ℓ : ℕ) (i : ZMod (S.n ℓ)) (z : ZMod S.L) :
    |(S.digit ℓ i z:ℝ)| ≤ 2*5^S.d := by
  have ht : 1 ≤ (S.N:ℝ)^301 := one_le_pow₀ (by linarith [S.real_large])
  have hl := S.digit_room.trans (div_le_self (by positivity) ht)
  have h1 := mul_le_mul_of_nonneg_left (S.frac_bound ℓ i).1
    (by positivity : 0 ≤ (5:ℝ)^S.d)
  have h2 := mul_le_mul_of_nonneg_left (S.frac_bound ℓ i).2
    (by positivity : 0 ≤ (5:ℝ)^S.d)
  have he := abs_le.mp (S.digit_error ℓ i z)
  unfold unitTarget at he
  exact abs_le.mpr ⟨by linarith,by linarith⟩


/-- A lift adds a multiple of the previous period to the parent. -/
def raw (ℓ : ℕ) (i : ZMod (S.n ℓ)) (b : ℤ) (z : ZMod S.L) : ℤ :=
  b + 5^S.depth ℓ * S.digit ℓ i z

lemma raw_injective (ℓ : ℕ) (i : ZMod (S.n ℓ)) (b : ℤ) : Function.Injective (S.raw ℓ i b) := by
  intro z w hz
  exact S.digit_injective _ _ (mul_left_cancel₀ (by positivity : (5:ℤ)^S.depth ℓ ≠ 0)
    (add_left_cancel hz))

lemma raw_near (ℓ : ℕ) (i : ZMod (S.n ℓ)) {b : ℤ} (hb : |(b:ℝ)| ≤ 5^S.depth ℓ)
    (z : ZMod S.L) : S.Near ℓ i (S.raw ℓ i b z) := by
  have ht : 0 ≤ S.target ℓ i :=
    mul_nonneg (S.M_pos ℓ).le (le_trans (by norm_num) (S.frac_bound ℓ i).1)
  have hl : 1 ≤ (S.L:ℝ) := by exact_mod_cast S.L_pos
  unfold Near
  refine (show |(|((S.raw ℓ i b z):ℝ)| - S.target ℓ i)| ≤
      |(S.raw ℓ i b z:ℝ) - S.target ℓ i| from by
        simpa only [abs_of_nonneg ht] using abs_abs_sub_abs_le
          (S.raw ℓ i b z:ℝ) (S.target ℓ i)).trans ?_
  rw [raw,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,target_split,
    add_sub_assoc,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (5:ℝ)^S.depth ℓ)]
  calc
    _ ≤ (5:ℝ)^S.depth ℓ + 5^S.depth ℓ*(9*(S.L:ℝ)) := add_le_add hb
      (mul_le_mul_of_nonneg_left (S.digit_error ℓ i z) (by positivity))
    _ ≤ 5^S.depth ℓ * (10*(S.L:ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (5:ℝ)^S.depth ℓ)]
    _ ≤ 5^S.depth ℓ * (5^S.d / (S.N:ℝ)^301) :=
      mul_le_mul_of_nonneg_left S.digit_room (by positivity)
    _ = _ := by rw [M,pow_add,mul_div_assoc]

end SectionFive.Scale

