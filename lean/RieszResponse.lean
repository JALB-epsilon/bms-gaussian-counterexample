import RieszProduct

/-!
# Response of a Riesz layer on and off its outer classes

Single digits give the prescribed coefficient. Nonblank words cost a
second factor of the largest coefficient. At most one single digit can
give the negative Haar multiplier when the depths increase.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity RieszDigits SparseSpectrum
open AtomicMellin (Sites rho Units₅)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace RieszDigits

def κ (n : ℕ) (m x : Sites 5) : ℝ := (kernel n (m.val-x.val)).re

lemma κ_cast (n : ℕ) (m x : Sites 5) : (κ n m x:ℂ) = kernel n (m.val-x.val) := by
  unfold κ kernel
  split_ifs <;> simp

lemma κ_bounds (n : ℕ) (m x : Sites 5) : -(1/4) ≤ κ n m x ∧ κ n m x ≤ 1 := by
  unfold κ kernel
  split_ifs <;> norm_num

lemma κ_neg {n : ℕ} {m x : Sites 5} (h : κ n m x < 0) :
    agree n m x ∧ ¬agree (n+1) m x := by
  constructor
  · by_contra hn
    simp [κ,kernel_zero hn] at h
  intro ha
  norm_num [κ,kernel_one ha] at h

lemma κ_unique {n k : ℕ} {m x : Sites 5} (h : κ n m x < 0) (g : κ k m x < 0) :
    n = k := by
  obtain ⟨hn,hn'⟩ := κ_neg h
  obtain ⟨hk,hk'⟩ := κ_neg g
  by_contra he
  rcases ne_iff_lt_or_gt.mp he with h'|h'
  · exact hn' (hk.weaken h')
  · exact hk' (hn.weaken h')

def weight (J : ℝ) (H e j : ℕ) := rho 5 J ^ depthAt H e j
def mass (J : ℝ) (H e q : ℕ) := ∑ j ∈ Finset.range q, weight J H e j

def average (J : ℝ) (H e q : ℕ) (m x : Sites 5) :=
  (∑ j ∈ Finset.range q, weight J H e j * κ (depthAt H e j) m x) / mass J H e q

variable {J : ℝ} {H e q : ℕ} {m x : Sites 5}

lemma weight_pos (J : ℝ) (H e j : ℕ) : 0 < weight J H e j :=
  pow_pos (ReturnBridge.rho_pos J) _

lemma weight_le (hJ : 0 < J) (H e j : ℕ) : weight J H e j ≤ 1 :=
  pow_le_one₀ (ReturnBridge.rho_pos J).le (ReturnBridge.rho_lt hJ).le

lemma mass_pos (J : ℝ) (H e : ℕ) (hq : 0 < q) : 0 < mass J H e q :=
  Finset.sum_pos (fun j _ => weight_pos J H e j) (Finset.nonempty_range_iff.mpr hq.ne')

lemma depth_le (j : ℕ) (hj : j < q) (hH : 2 ≤ H) :
    depthAt H e j + 1 ≤ H + (q-1)*e := by
  unfold depthAt
  have := Nat.mul_le_mul_right e (show j ≤ q-1 by omega)
  omega

lemma mass_ge (hJ : 0 < J) (H e q : ℕ) (hH : 2 ≤ H) :
    (q:ℝ) * rho 5 J ^ (H + (q-1)*e) ≤ mass J H e q := by
  have he : ∀ j ∈ Finset.range q, rho 5 J ^ (H + (q-1)*e) ≤ weight J H e j :=
    fun j hj => pow_le_pow_of_le_one (ReturnBridge.rho_pos J).le (ReturnBridge.rho_lt hJ).le
      ((Nat.le_succ _).trans (depth_le _ (Finset.mem_range.mp hj) hH))
  simpa [mass] using Finset.sum_le_sum he

theorem average_bounds (J : ℝ) (H e : ℕ) (hq : 0 < q) (m x : Sites 5) :
    -(1/4) ≤ average J H e q m x ∧ average J H e q m x ≤ 1 := by
  have hp := mass_pos J H e hq
  unfold average
  constructor
  · rw [le_div_iff₀ hp,mul_comm,mass,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (κ_bounds _ _ _).1 (weight_pos J H e j).le
  rw [div_le_iff₀ hp, one_mul,mass]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (weight_pos J H e j).le (κ_bounds _ _ _).2

theorem average_lower (hJ : 0 < J) (H : ℕ) (he : 0 < e) (hq : 0 < q) (m x : Sites 5) :
    -(1/4) / mass J H e q ≤ average J H e q m x := by
  unfold average
  apply div_le_div_of_nonneg_right _ (mass_pos J H e hq).le
  by_cases hh : ∃ j ∈ Finset.range q, κ (depthAt H e j) m x < 0
  · obtain ⟨j,hj,hk⟩ := hh
    rw [← Finset.add_sum_erase _ _ hj]
    refine le_add_of_le_of_nonneg ?_ ?_
    · have ht := mul_le_mul_of_nonneg_left (κ_bounds (depthAt H e j) m x).1
        (weight_pos J H e j).le
      linarith [weight_le hJ H e j]
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg (weight_pos J H e i).le
    by_contra! hn
    have hd := κ_unique hn hk
    have hi' : i*e = j*e := Nat.add_left_cancel hd
    exact (Finset.mem_erase.mp hi).1 (Nat.eq_of_mul_eq_mul_right he hi')
  push Not at hh
  exact le_trans (by norm_num : -(1/4:ℝ) ≤ 0) (Finset.sum_nonneg fun j hj =>
    mul_nonneg (weight_pos J H e j).le (hh j hj))

theorem average_core (J : ℝ) (hq : 0 < q) (hH : 2 ≤ H)
    (hm : agree (H + (q-1)*e) m x) : average J H e q m x = 1 := by
  rw [average, div_eq_one_iff_eq (mass_pos J H e hq).ne', mass]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [κ, kernel_one (hm.weaken (depth_le _ (Finset.mem_range.mp hj) hH))]

namespace Blocks
variable {ι : Type*} [Fintype ι] {a : ι → Sites 5} {M d : ℝ}
variable (b : Blocks a M d H e)
variable {A : ι → ℂ} {R : ℝ}

lemma batch_single (hJ : 0 < J) (m : Sites 5) (A : ι → ℂ) (j : ℕ) (i : ι)
    (ha : agree (depthAt H e j) m (a i)) :
    increment J m (b.batch A j) = (↑(weight J H e j * κ (depthAt H e j) m (a i)):ℂ) * A i := by
  have ht : agree (depthAt H e j) m (b.unit (i,blank ι j)) := by rwa [b.unit_blank]
  rw [batch, (b.distinct j).at_match hJ (b.depth_pos j) _ m _ ht]
  simp only [b.unit_blank, coeff_blank, Complex.ofReal_mul,κ_cast,weight]
  ring

lemma batch_other (hJ : 0 < J) (m : Sites 5) (j : ℕ)
    (hA : ∀ i, ‖A i‖ ≤ R) (hr : R ≤ 1)
    (ha : ∀ i, ¬agree (depthAt H e j) m (a i)) :
    ‖increment J m (b.batch A j)‖ ≤ weight J H e j * R^2 := by
  refine (b.distinct j).bound hJ (b.depth_pos j) _ _ (sq_nonneg R) ?_
  intro p hp
  have hw : p.2 ≠ blank ι j := by
    rintro hw
    rcases p with ⟨i,w⟩
    change w = blank ι j at hw
    subst w
    rw [b.unit_blank] at hp
    exact ha i hp
  rw [norm_mul,norm_neg,sq]
  exact mul_le_mul (hA _) (coeff_le hA hr _ hw) (norm_nonneg _) ((norm_nonneg _).trans (hA p.1))

lemma batch_partial (hJ : 0 < J) (m : Sites 5) (j : ℕ) (i : ι)
    (hA : ∀ i, ‖A i‖ ≤ R) (hr : R ≤ 1) (ha : agree (H-1) m (a i)) :
    ‖increment J m (b.batch A j) - (↑(weight J H e j * κ (depthAt H e j) m (a i)):ℂ) * A i‖ ≤
      (weight J H e j - weight J H e j * κ (depthAt H e j) m (a i)) * R^2 := by
  by_cases ht : agree (depthAt H e j) m (a i)
  · rw [b.batch_single hJ m _ j i ht, sub_self, norm_zero, ← mul_one_sub]
    exact mul_nonneg (mul_nonneg (weight_pos _ _ _ _).le
      (sub_nonneg.mpr (κ_bounds _ _ _).2)) (sq_nonneg _)
  have hm : ∀ k, ¬agree (depthAt H e j) m (a k) := by
    intro k hk
    have hi := b.base_distinct (ha.symm.trans (hk.weaken (Nat.le_add_right _ _)))
    exact ht (hi.symm ▸ hk)
  simpa [κ, kernel_zero ht] using b.batch_other hJ m j hA hr hm

theorem layer_other (hJ : 0 < J) (m : Sites 5) (q : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hA : ∀ i, ‖A i‖ ≤ R) (hr : R ≤ 1)
    (ha : ∀ i, ¬agree (H-1) m (a i)) :
    ‖increment J m (b.layer A q γ)‖ ≤ γ * mass J H e q * R^2 := by
  rw [b.layer_increment hJ, mass, Finset.mul_sum, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, Complex.norm_of_nonneg hγ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (b.batch_other hJ m j hA hr
    (fun i h => ha i (h.weaken (Nat.le_add_right _ _)))) hγ

/-- The error on a class carries an extra factor 1−c, the fraction of
the single-digit response that failed to arrive. -/
theorem layer_partial (hJ : 0 < J) (m : Sites 5) (hq : 0 < q) {γ : ℝ}
    (hγ : 0 ≤ γ) (i : ι) (hA : ∀ i, ‖A i‖ ≤ R) (hr : R ≤ 1)
    (ha : agree (H-1) m (a i)) :
    ‖increment J m (b.layer A q γ) -
      (average J H e q m (a i):ℂ) * (↑(γ * mass J H e q) * A i)‖ ≤
      (1 - average J H e q m (a i)) * (γ * mass J H e q * R^2) := by
  let w := weight J H e
  let t := fun j => w j * κ (depthAt H e j) m (a i)
  have hav : average J H e q m (a i) * mass J H e q =
      ∑ j ∈ Finset.range q, t j := div_mul_cancel₀ _ (mass_pos J H e hq).ne'
  have hl : (average J H e q m (a i):ℂ) * (↑(γ * mass J H e q) * A i) =
      ∑ j ∈ Finset.range q, (γ:ℂ) * (↑(t j) * A i) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← hav]
    push_cast
    ring
  have hu : (1 - average J H e q m (a i)) * (γ * mass J H e q * R^2) =
      ∑ j ∈ Finset.range q, γ * ((w j - t j) * R^2) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, ← hav]
    change _ = γ * ((mass J H e q - _) * R^2)
    ring
  rw [b.layer_increment hJ,hl,hu, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub, norm_mul, Complex.norm_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left (b.batch_partial hJ m j i hA hr ha) hγ

theorem layer_core (hJ : 0 < J) (m : Sites 5) (γ : ℝ) (A : ι → ℂ)
    (i : ι) (ha : agree (H + (q-1)*e) m (a i)) :
    increment J m (b.layer A q γ) = (↑(γ * mass J H e q):ℂ) * A i := by
  rw [b.layer_increment hJ, mass, Complex.ofReal_mul,Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hc := ha.weaken (depth_le _ (Finset.mem_range.mp hj) b.depth)
  rw [b.batch_single hJ _ _ _ i (hc.weaken (Nat.le_succ _))]
  simp [κ, kernel_one hc, mul_assoc]

end Blocks
#print axioms average_lower
#print axioms Blocks.layer_partial
#print axioms Blocks.layer_other
#print axioms Blocks.layer_core
end RieszDigits
