import SiteTree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The dyadic scales in Section 5

N is a power of two. A level doubles the grid size and adds 2d plus
(q−1)e digits. The auxiliary depth at level zero is D₋₁ = 0.
The grid sizes and integer depths are explicit functions of N.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive

structure Scale where
  N : ℕ
  large : 64 ≤ N
  dyadic : ∃ a : ℕ, N = 2^a

theorem arbitrarily_large (m : ℕ) : ∃ S : Scale, m ≤ S.N := by
  have hm : max 64 m ≤ 2^(max 64 m) := Nat.lt_two_pow_self.le
  exact ⟨⟨_,(le_max_left _ _).trans hm,_,rfl⟩,(le_max_right _ _).trans hm⟩

namespace Scale
variable (S : Scale)

lemma Npos : 0 < S.N := by have := S.large; omega
lemma real_large : 64 ≤ (S.N:ℝ) := by exact_mod_cast S.large
lemma real_pos : 0 < (S.N:ℝ) := Nat.cast_pos.mpr S.Npos
lemma log_pos : 0 < Real.log (S.N:ℝ) := Real.log_pos (by linarith [S.real_large])

/-- Dyadic grid sizes. -/
def n (ℓ : ℕ) := 2^ℓ*S.N

lemma n_pos (ℓ : ℕ) : 0 < S.n ℓ := Nat.mul_pos (by positivity) S.Npos
instance n_ne (ℓ : ℕ) : NeZero (S.n ℓ) := ⟨(S.n_pos ℓ).ne'⟩

@[simp] lemma n_zero : S.n 0 = S.N := by simp [n]
lemma n_succ (ℓ : ℕ) : S.n (ℓ+1) = 2 * S.n ℓ := by rw [n,n,pow_succ',mul_assoc]
lemma n_real (ℓ : ℕ) : (S.n ℓ:ℝ) = 2^ℓ*S.N := by simp [n]
lemma n_large (ℓ : ℕ) : S.N ≤ S.n ℓ := Nat.le_mul_of_pos_left _ (by positivity)
lemma n_early {ℓ : ℕ} (h : ℓ ≤ 2) : S.n ℓ ≤ 4*S.N :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)

/-- Position of a point on the unit circle before the displacement. -/
def x (ℓ : ℕ) (i : ZMod (S.n ℓ)) := (i.val:ℝ) / (S.n ℓ:ℝ)

lemma x_nonneg (ℓ : ℕ) (i : ZMod (S.n ℓ)) : 0 ≤ S.x ℓ i := by unfold x; positivity

lemma x_lt (ℓ : ℕ) (i : ZMod (S.n ℓ)) : S.x ℓ i < 1 :=
  (div_lt_one (by exact_mod_cast S.n_pos ℓ)).mpr (by exact_mod_cast i.val_lt)

/-- The parent of the two children 2r and 2r+1 is r. -/
def parent (ℓ : ℕ) (i : ZMod (S.n (ℓ+1))) : ZMod (S.n ℓ) := ↑(i.val/2)

lemma parent_val (ℓ : ℕ) (i : ZMod (S.n (ℓ+1))) :
    (S.parent ℓ i).val = i.val/2 := by
  apply ZMod.val_natCast_of_lt
  have := i.val_lt.trans_eq (S.n_succ ℓ)
  omega

lemma parent_eq {ℓ : ℕ} {i j : ZMod (S.n (ℓ+1))} (h : S.parent ℓ i = S.parent ℓ j)
    (hbit : i.val%2 = j.val%2) : i = j := by
  have hv := congrArg ZMod.val h
  rw [S.parent_val,S.parent_val] at hv
  exact ZMod.val_injective _ (by omega)

lemma x_parent (ℓ : ℕ) (i : ZMod (S.n (ℓ+1))) :
    S.x (ℓ+1) i - S.x ℓ (S.parent ℓ i) = (↑(i.val%2) : ℝ) / (S.n (ℓ+1):ℝ) := by
  have hn : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos _)
  have he : (i.val:ℝ) = ↑(i.val%2) + 2*(↑(i.val/2):ℝ) := by exact_mod_cast (Nat.mod_add_div i.val 2).symm
  unfold x
  rw [S.parent_val,he]
  have hn' : (S.n (ℓ+1):ℝ) = 2*(S.n ℓ:ℝ) := by rw [S.n_succ]; push_cast; rfl
  rw [hn']
  field_simp
  ring

def digits (a : ℕ) := ⌈(a:ℝ) * Real.log S.N / Real.log 5⌉₊
def d := S.digits 2000
def e := S.digits 20

def q : ℕ → ℕ
  | 0 => ⌈(S.N:ℝ)^(51/50:ℝ)⌉₊
  | 1 => ⌈(S.N:ℝ)^(3/5:ℝ)⌉₊
  | 2 => ⌈(S.N:ℝ)^(1/5:ℝ)⌉₊
  | _+3 => 1

lemma q_pos (ℓ : ℕ) : 0 < S.q ℓ := by
  have := S.real_pos
  match ℓ with
  | 0 | 1 | 2 => rw [q]; exact Nat.ceil_pos.mpr (by positivity)
  | _+3 => exact Nat.zero_lt_one

lemma digit_bounds (a : ℕ) :
    (a:ℝ)*Real.log S.N ≤ (S.digits a:ℝ)*Real.log 5 ∧
    (S.digits a:ℝ)*Real.log 5 < (a:ℝ)*Real.log S.N + Real.log 5 := by
  have hb := Real.log_pos (by norm_num : (1:ℝ)<5)
  have := S.log_pos
  refine ⟨(div_le_iff₀ hb).mp (Nat.le_ceil _),?_⟩
  have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ (a:ℝ)*Real.log S.N/Real.log 5)
  have he' := mul_lt_mul_of_pos_right he hb
  rw [add_mul,div_mul_cancel₀ _ hb.ne',one_mul] at he'
  exact he'

lemma digit_power (a : ℕ) :
    (S.N:ℝ)^a ≤ 5^S.digits a ∧ (5:ℝ)^S.digits a < 5*(S.N:ℝ)^a := by
  have hs := S.real_pos
  obtain ⟨ha,hb⟩ := S.digit_bounds a
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    ← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,add_comm (Real.log 5)]
  exact ⟨ha,hb⟩

lemma digits_large (a : ℕ) : a ≤ S.digits a := by
  have hb := Real.log_pos (by norm_num : (1:ℝ)<5)
  have hn : Real.log 5 ≤ Real.log S.N :=
    Real.log_le_log (by norm_num) (by linarith [S.real_large])
  have hl := (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg a)).trans (S.digit_bounds a).1
  exact_mod_cast (le_of_mul_le_mul_right hl hb)

lemma d_large : 2000 ≤ S.d := S.digits_large _
lemma e_large : 20 ≤ S.e := S.digits_large _
lemma d_power : (S.N:ℝ)^2000 ≤ 5^S.d ∧ (5:ℝ)^S.d < 5*(S.N:ℝ)^2000 := S.digit_power _
lemma e_power : (S.N:ℝ)^20 ≤ 5^S.e ∧ (5:ℝ)^S.e < 5*(S.N:ℝ)^20 := S.digit_power _

def jump (ℓ : ℕ) := 2*S.d + (S.q ℓ - 1)*S.e
def depth : ℕ → ℕ
  | 0 => 0
  | ℓ+1 => depth ℓ + S.jump ℓ

def H (ℓ : ℕ) := S.depth ℓ + 2*S.d
def D (ℓ : ℕ) := S.depth (ℓ+1)
def M (ℓ : ℕ) := (5:ℝ)^(S.depth ℓ + S.d)

lemma M_pos (ℓ : ℕ) : 0 < S.M ℓ := by unfold M; positivity
lemma depth_zero : S.depth 0 = 0 := rfl
lemma depth_succ (ℓ : ℕ) : S.depth (ℓ+1) = S.depth ℓ + S.jump ℓ := rfl
lemma D_eq (ℓ : ℕ) : S.D ℓ = S.H ℓ + (S.q ℓ - 1)*S.e := by
  rw [D,depth_succ,jump,H,add_assoc]
lemma H_first (ℓ : ℕ) : 2 ≤ S.H ℓ := by unfold H; have := S.d_large; omega
lemma H_range (ℓ : ℕ) : S.H ℓ ≤ S.D ℓ := by rw [S.D_eq]; omega
lemma depth_gap (ℓ : ℕ) : S.D ℓ + 2 ≤ S.H (ℓ+1)-1 := by
  unfold D H
  have := S.d_large
  omega

lemma D_tail (ℓ : ℕ) : S.D (ℓ+2) = S.D 2 + 2*S.d*ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [show ℓ+1+2 = (ℓ+2)+1 by omega,S.D_eq,H]
    change S.D (ℓ+2) + 2*S.d + (S.q (ℓ+3)-1)*S.e = _
    rw [ih,q]
    ring


lemma d_exp : 100 ≤ (5:ℝ)^S.d := by
  exact (show (100:ℝ) ≤ 5^3 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) (by have := S.d_large; omega))

lemma H_exponent (ℓ : ℕ) : (5:ℝ)^S.H ℓ = S.M ℓ * 5^S.d := by
  rw [M, ← pow_add, H]
  congr 1
  omega

lemma D_exponent (ℓ : ℕ) : S.M ℓ * 5^S.d ≤ (5:ℝ)^S.D ℓ := by
  rw [← S.H_exponent]
  exact pow_le_pow_right₀ (by norm_num) (S.H_range _)

lemma light (ℓ : ℕ) : 4*S.M ℓ < (5:ℝ)^(S.H ℓ-1) := by
  rw [← mul_lt_mul_iff_left₀ (by norm_num : (0:ℝ)<5),← pow_succ,
    Nat.sub_add_cancel (by have := S.H_first ℓ; omega),S.H_exponent]
  nlinarith [S.d_exp,S.M_pos ℓ]

lemma small_parent (ℓ : ℕ) : 100*S.M ℓ ≤ (5:ℝ)^S.D ℓ :=
  (mul_le_mul_of_nonneg_right S.d_exp (S.M_pos ℓ).le).trans
    ((mul_comm _ _).trans_le (S.D_exponent ℓ))

lemma M_next (ℓ : ℕ) : S.M (ℓ+1) = 5^S.D ℓ * (5:ℝ)^S.d := by
  rw [M,pow_add,D]

lemma M_ratio (ℓ : ℕ) : S.M (ℓ+1) = S.M ℓ * 5^S.jump ℓ := by
  rw [M,M,depth_succ,← pow_add]
  congr 1
  omega

lemma grows (ℓ : ℕ) : 20*S.M ℓ < S.M (ℓ+1) := by
  rw [S.M_next]
  have h1 := S.small_parent ℓ
  have h2 := S.d_exp
  have h3 : 0 < (5:ℝ)^S.D ℓ := by positivity
  nlinarith [S.M_pos ℓ]

lemma M_increases : StrictMono S.M :=
  strictMono_nat_of_lt_succ fun ℓ => by linarith [S.M_pos ℓ,S.grows ℓ]

lemma M_unbounded : Tendsto S.M atTop atTop := by
  have ht : Tendsto (fun i : ℕ => (5:ℝ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine tendsto_atTop_mono (fun i => ?_) ht
  have h : i ≤ S.depth i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [S.depth_succ,jump]
      have := S.d_large
      omega
  exact pow_le_pow_right₀ (by norm_num) (h.trans (Nat.le_add_right _ _))

end Scale
end SectionFive
