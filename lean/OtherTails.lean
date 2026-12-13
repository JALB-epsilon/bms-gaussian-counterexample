import DensityRealization

/-!
# The contribution after the last class

For any integer in a last class, every later layer is outside all its
own classes. The late errors form a geometric tail. A later product
is possible only above the next frequency threshold.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitDensity SectionSix.Tree
open AtomicMellin (Sites rho Units₅ step padicZ displacement uniformValue)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)

def displacementAt (s : S.Signs) (J : ℝ) (δ : S.Shift) (m : Sites 5) :=
  displacement (padicZ (S.eta s J δ) J) J m

def exceptional (ℓ : ℕ) (m : Sites 5) : Prop :=
  ℓ ≤ 1 ∧ S.M (ℓ+1)/10 ≤ |(m.val:ℝ)|

instance exceptional_dec (ℓ : ℕ) (m : Sites 5) : Decidable (S.exceptional ℓ m) := by
  unfold exceptional
  infer_instance

def exceptionAllowance (ℓ : ℕ) (m : Sites 5) :=
  if S.exceptional ℓ m then S.increment (ℓ+1)/8 else 0

def reserveTail (ℓ : ℕ) (m : Sites 5) :=
  if S.exceptional ℓ m then min 1 (S.increment (ℓ+1)) / 32 else 0

def additions (s : S.Signs) (J : ℝ) (δ : S.Shift) (m : Sites 5) (ℓ : ℕ) :=
  UnitHaar.increment J m (S.layerArray s J δ ℓ)

lemma inv_grid_sum (a : ℕ) :
    HasSum (fun k => 1/(S.n (k+a):ℝ)) (2/(S.n a:ℝ)) := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
    (1/(S.n a:ℝ))
  have he : ((1:ℝ)-1/2)⁻¹ * (1/(S.n a:ℝ)) = 2/(S.n a:ℝ) := by ring
  rw [he] at hs
  have hu : (fun k => 1/(S.n (k+a):ℝ)) = fun k => (1/2:ℝ)^k * (1/(S.n a:ℝ)) := by
    funext k
    rw [S.n_real,S.n_real,pow_add,div_pow,one_pow]
    field_simp
  rwa [hu]

lemma sum_bound {F : ℕ → ℂ} {B : ℝ} (a b : ℕ)
    (hf : ∀ k, ‖F k‖ ≤ 1/(S.n (k+a):ℝ) + (if k<b then B else 0)) :
    ‖∑' k, F k‖ ≤ 2/(S.n a:ℝ) + b*B := by
  have hs : HasSum (fun k => if k<b then B else 0) ((b:ℝ)*B) := by
    have he : ∑ k ∈ Finset.range b, (if k<b then B else 0) = (b:ℝ)*B := by
      rw [Finset.sum_congr rfl (g:=fun _ => B) (fun k hk => if_pos (Finset.mem_range.mp hk))]
      simp
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero (s:=Finset.range b) (fun k hk => by simp [Finset.mem_range.mpr.mt hk])
  have ht := (S.inv_grid_sum a).add hs
  have hu := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hf ht.summable
  exact (norm_tsum_le_tsum_norm hu).trans ((hu.tsum_le_tsum hf ht.summable).trans_eq ht.tsum_eq)

namespace DensityInputs
variable {S : Scale} {J : ℝ} {δ : S.Shift} {s : S.Signs} (h : S.DensityInputs J δ)
include h

lemma reserve_bounds (ℓ : ℕ) (m : Sites 5) :
    0 ≤ S.reserveTail ℓ m ∧ S.reserveTail ℓ m ≤ 1/32 ∧
    3*S.reserveTail ℓ m ≤ S.exceptionAllowance ℓ m := by
  unfold reserveTail exceptionAllowance
  have ht := h.increment_nonneg (ℓ+1)
  split
  · refine ⟨div_nonneg (le_min zero_le_one ht) (by norm_num),?_,?_⟩
    · linarith [min_le_left (1:ℝ) (S.increment (ℓ+1))]
    linarith [min_le_right (1:ℝ) (S.increment (ℓ+1))]
  norm_num

lemma last_early {m : Sites 5} {ℓ j : ℕ} (hj : ℓ < j) (hu : j ≤ 2)
    (hm : S.M j/10 ≤ |(m.val:ℝ)|) : S.earlyError j ≤ S.reserveTail ℓ m / 2 := by
  have hx : S.exceptional ℓ m := ⟨by omega,le_trans
    (div_le_div_of_nonneg_right (S.M_increases.monotone hj) (by norm_num)) hm⟩
  rw [reserveTail,if_pos hx]
  have he := S.earlyError_le j
  by_cases h0 : ℓ = 0
  · subst ℓ
    rw [min_eq_left h.schedule.first.1]
    linarith
  have hl : ℓ=1 := by omega
  have hk : j=2 := by omega
  subst ℓ j
  have ht := h.earlyError_gap (by decide : 2 ≤ 2)
  norm_num at ht
  rw [min_def]
  split <;> linarith [h.increment_nonneg 2]

lemma last_term (hs : S.Balanced s) {m : Sites 5} {ℓ : ℕ} {i : (S.tree s).Label ℓ}
    (hm : (S.tree s).Last ℓ i m) (k : ℕ) :
    ‖S.additions s J δ m (k+(ℓ+1))‖ ≤
    1/(S.n (k+(ℓ+1)):ℝ) + (if k<2 then S.reserveTail ℓ m / 2 else 0) := by
  let j := k+(ℓ+1)
  have hj : ℓ < j := by unfold j; omega
  have hx := (h.localized hs j).other m (hm.2 j hj)
  have hr := (h.reserve_bounds ℓ m).1
  change ‖UnitHaar.increment J m (S.layerArray s J δ j)‖ ≤ 1/(S.n j:ℝ) + _
  by_cases hu : j ≤ 2
  · rw [if_pos (by unfold j at hu; omega : k<2)]
    by_cases he : S.M j/10 ≤ |(m.val:ℝ)|
    · rw [awayError,if_pos hu] at hx
      exact hx.trans (le_add_of_nonneg_of_le (by positivity) (h.last_early hj hu he))
    rw [(h.localized hs j).small m (lt_of_not_ge he),norm_zero]
    positivity
  rw [awayError,if_neg hu] at hx
  exact hx.trans (le_add_of_nonneg_right (by split <;> positivity))

theorem last_tail (hs : S.Balanced s) {m : Sites 5} {ℓ : ℕ} {i : (S.tree s).Label ℓ}
    (hm : (S.tree s).Last ℓ i m) :
    ‖∑' k, S.additions s J δ m (k+(ℓ+1))‖ ≤ 1/(S.n ℓ:ℝ) + S.reserveTail ℓ m := by
  apply (S.sum_bound (ℓ+1) 2 (h.last_term hs hm)).trans_eq
  rw [S.n_succ]
  push_cast
  ring

theorem exterior_rate (hs : S.Balanced s) {m : Sites 5}
    (hm : ∀ ℓ i, ¬(S.tree s).outer ℓ i m) :
    ‖padicZ (S.eta s J δ) J m - ↑(uniformValue 5 J)‖ ≤ 1 := by
  rw [eta,(h.valid hs).rate_series h.J_pos,add_sub_cancel_left]
  have he (k : ℕ) : ‖S.additions s J δ m k‖ ≤ 1/(S.n (k+0):ℝ) +
      (if k<3 then (1/100:ℝ) else 0) := by
    apply ((h.localized hs k).other m (hm k)).trans
    by_cases hu : k < 3
    · rw [if_pos hu,awayError,if_pos (by omega : k ≤ 2)]
      exact le_add_of_nonneg_of_le (by positivity) (S.earlyError_le _)
    rw [if_neg hu,awayError,if_neg (by omega : ¬k≤2),add_zero,Nat.add_zero]
  apply (S.sum_bound 0 3 he).trans
  rw [n_zero]
  have hN := S.real_large
  have hx := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num) hN
  push_cast
  linarith

theorem exterior (hs : S.Balanced s) {m : Sites 5}
    (hm : ∀ ℓ i, ¬(S.tree s).outer ℓ i m) :
    ‖S.displacementAt s J δ m‖ ≤ 3 := by
  have hE : ‖padicZ (S.eta s J δ) J m - targetRate J 0‖ ≤ 1 := by
    simpa [targetRate] using h.exterior_rate hs hm
  have he := Rate.invert h.J_pos h.step_le (z:=0) (by simp) hE (by linarith [h.step_le])
  rw [sub_zero,mul_one] at he
  exact he

theorem small (hs : S.Balanced s) (m : Sites 5) (hm : |(m.val:ℝ)| < S.M 0 / 10) :
    S.displacementAt s J δ m = 0 := (h.realization hs).small_displacement m hm

#print axioms last_tail
#print axioms exterior
#print axioms small
end DensityInputs
end SectionFive.Scale
