import CyclicModes

/-!
# A real cutoff built from Fejér kernels

Two differences of Fejér numerators give the exact plateau and support
required by Section 6. Their positive means give a direct bound on the
sum of absolute kernel values. Section 6 uses this piecewise
linear multiplier on each of the later grids.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity SignedGrid IntegerBands
open AtomicMellin (Sites rho Units₅)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace CyclicModes

variable {N : ℕ} [NeZero N]

def trapezoid (a b : ℕ) (x : ZMod N) : ℂ :=
  ↑((weight b x - weight a x) / ((b:ℝ)-a))

def ramp (a b : ℕ) (k : ℤ) : ℝ :=
  (((b-k.natAbs : ℕ):ℝ) - ((a-k.natAbs : ℕ):ℝ)) / ((b:ℝ)-a)

lemma coeff_trapezoid {a b : ℕ} (ha : a ≤ b) (k : ℤ) (hk : k.natAbs+b ≤ N) :
    coeff (N:=N) (trapezoid a b) k = (ramp a b k : ℂ) := by
  unfold coeff trapezoid ramp
  simp only [Complex.ofReal_div, Complex.ofReal_sub,Complex.ofReal_natCast,
    div_mul_eq_mul_div,sub_mul,← Finset.sum_div,Finset.sum_sub_distrib,
    weight_mode b k hk, weight_mode a k (by omega : k.natAbs+a ≤ N)]
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← mul_sub, mul_div_assoc, mul_div_cancel_left₀ _ hn]

lemma trapezoid_bound {a b : ℕ} (ha : a < b) (hb : b ≤ N)
    (h : (b:ℝ) + a ≤ 10*((b:ℝ)-a)) :
    (∑ x : ZMod N, ‖trapezoid a b x‖) ≤ N * (10:ℝ) := by
  have hp : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast ha)
  calc
    _ ≤ ∑ x : ZMod N, (weight b x + weight a x) / ((b:ℝ)-a) := by
      apply Finset.sum_le_sum
      intro x _
      rw [trapezoid,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hp]
      apply div_le_div_of_nonneg_right _ hp.le
      simpa [abs_of_nonneg (weight_nonneg _ _)] using abs_sub (weight b x) (weight a x)
    _ = ((N:ℝ)*b + N*a)/((b:ℝ)-a) := by
      rw [← Finset.sum_div,Finset.sum_add_distrib,weight_sum _ hb,
        weight_sum _ (ha.le.trans hb)]
    _ ≤ _ := by
      rw [div_le_iff₀ hp,← mul_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)

lemma ramp_one {a b : ℕ} (ha : a < b) {k : ℤ} (h : k.natAbs ≤ a) :
    ramp a b k = 1 := by
  have hp : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast ha)
  rw [ramp,Nat.cast_sub (h.trans ha.le),Nat.cast_sub h,sub_sub_sub_cancel_right,div_self hp.ne']

lemma ramp_zero {a b : ℕ} (ha : a ≤ b) {k : ℤ} (h : b ≤ k.natAbs) :
    ramp a b k = 0 := by
  simp [ramp,Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (ha.trans h)]

lemma ramp_range {a b : ℕ} (ha : a < b) (k : ℤ) : 0 ≤ ramp a b k ∧ ramp a b k ≤ 1 := by
  by_cases hk : k.natAbs ≤ a
  · simp [ramp_one ha hk]
  by_cases hb : b ≤ k.natAbs
  · simp [ramp_zero ha.le hb]
  have hp : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast ha)
  have hn : (a:ℝ) ≤ k.natAbs := by exact_mod_cast le_of_not_ge hk
  rw [ramp,Nat.cast_sub (le_of_not_ge hb), Nat.sub_eq_zero_of_le (le_of_not_ge hk),
    Nat.cast_zero,sub_zero]
  exact ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast le_of_not_ge hb)) hp.le,
    (div_le_one hp).mpr (by linarith)⟩

/-- The two ramps have disjoint sloping intervals. -/
structure Cutoff (M : ℝ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  low : M/10 ≤ a
  low_gap : a < b
  middle : (b:ℝ) ≤ M/6
  high : 3*M/2 ≤ c
  high_gap : c < d
  stop : (d:ℝ) ≤ 2*M
  low_sum : (b:ℝ)+a ≤ 10*((b:ℝ)-a)
  high_sum : (d:ℝ)+c ≤ 10*((d:ℝ)-c)

def cutoff (M : ℝ) (hM : 100 ≤ M) : Cutoff M := by
  have ha := Nat.le_ceil (M/10)
  have ha' := Nat.ceil_lt_add_one (by linarith : (0:ℝ)≤M/10)
  have hb := Nat.floor_le (by linarith : (0:ℝ)≤M/6)
  have hb' := Nat.lt_floor_add_one (M/6)
  have hc := Nat.le_ceil (3*M/2)
  have hc' := Nat.ceil_lt_add_one (by linarith : (0:ℝ)≤3*M/2)
  have hd := Nat.floor_le (by linarith : (0:ℝ)≤2*M)
  have hd' := Nat.lt_floor_add_one (2*M)
  exact ⟨_,_,_,_,ha, Nat.cast_lt (α:=ℝ) |>.mp (by linarith),hb,hc,
    Nat.cast_lt (α:=ℝ) |>.mp (by linarith),hd,by linarith,by linarith⟩

namespace Cutoff
variable {M : ℝ} (s : Cutoff M)

def kernel (x : ZMod N) := trapezoid s.c s.d x - trapezoid s.a s.b x
def transfer (k : ℤ) := ramp s.c s.d k - ramp s.a s.b k

lemma middle_gap : s.b ≤ s.c := by
  have hp : 0 ≤ M := by linarith [s.stop,Nat.cast_nonneg (α:=ℝ) s.d]
  exact Nat.cast_le (α:=ℝ) |>.mp (by linarith [s.middle,s.high])

lemma real (x : ZMod N) : conj (s.kernel x) = s.kernel x := by simp [kernel,trapezoid]

theorem norm_bound (h : 4*M < (N:ℝ)) : (∑ x : ZMod N, ‖s.kernel x‖) ≤ N * (20:ℝ) := by
  have hd : s.d ≤ N := Nat.cast_le (α:=ℝ) |>.mp (by linarith [s.stop,Nat.cast_nonneg (α:=ℝ) s.d])
  have hb := s.middle_gap.trans (s.high_gap.le.trans hd)
  refine (Finset.sum_le_sum (s:=Finset.univ) fun x _ =>
    norm_sub_le (trapezoid s.c s.d x) (trapezoid s.a s.b x)).trans ?_
  rw [Finset.sum_add_distrib]
  linarith [trapezoid_bound s.high_gap hd s.high_sum,trapezoid_bound s.low_gap hb s.low_sum]

theorem formula (h : 4*M < (N:ℝ)) (k : ZMod N) :
    coeff (N:=N) s.kernel k.valMinAbs = (s.transfer k.valMinAbs : ℂ) := by
  have hd : 2*s.d < N := by exact_mod_cast (show 2*(s.d:ℝ)<N by linarith [s.stop])
  have hx := k.natAbs_valMinAbs_le
  have hb := s.middle_gap.trans s.high_gap.le
  unfold kernel
  rw [coeff_sub,coeff_trapezoid s.high_gap.le _ (by omega),
    coeff_trapezoid s.low_gap.le _ (by omega),transfer,Complex.ofReal_sub]

lemma bound (k : ℤ) : |s.transfer k| ≤ 1 := by
  rw [transfer, abs_le]
  have h := ramp_range s.high_gap k
  have h' := ramp_range s.low_gap k
  constructor <;> linarith

lemma plateau {k : ℤ} (hlo : M/6 ≤ |(k:ℝ)|) (hhi : |(k:ℝ)| ≤ 3*M/2) :
    s.transfer k = 1 := by
  have hl : s.b ≤ k.natAbs := by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact_mod_cast s.middle.trans hlo
  have hh : k.natAbs ≤ s.c := by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact_mod_cast hhi.trans s.high
  rw [transfer,ramp_one s.high_gap hh,ramp_zero s.low_gap.le hl,sub_zero]

lemma support {k : ℤ} (h : s.transfer k ≠ 0) : M/10 < |(k:ℝ)| ∧ |(k:ℝ)| < 2*M := by
  constructor
  · by_contra! hn
    have hl : k.natAbs ≤ s.a := by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact_mod_cast hn.trans s.low
    exact h (by rw [transfer,ramp_one s.low_gap hl,
      ramp_one s.high_gap (hl.trans (s.low_gap.le.trans s.middle_gap)),sub_self])
  by_contra! hn
  have hh : s.d ≤ k.natAbs := by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact_mod_cast s.stop.trans hn
  exact h (by rw [transfer,ramp_zero s.high_gap.le hh,
    ramp_zero s.low_gap.le (s.middle_gap.trans (s.high_gap.le.trans hh)),sub_self])

#print axioms cutoff
#print axioms norm_bound
#print axioms formula
#print axioms plateau
#print axioms support
end Cutoff
end CyclicModes
