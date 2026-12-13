import RieszDigits

/-!
# Localization of a primitive Fourier polynomial

At depth n+1 the Fourier response on units only sees residues modulo
5^n. When the frequency labels are distinct modulo 5^n, every integer
therefore sees at most one coefficient. The same calculation is used
for Riesz products and for clipped polynomials.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity
open AtomicMellin (Sites rho)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SparseSpectrum
variable {ι : Type*} [Fintype ι]

def poly (n : ℕ) (a : ι → Sites 5) (c : ι → ℂ) (u : AtomicMellin.Units₅) :=
  ∑ i, c i * char n (-(a i).val) u

def Isolated (n : ℕ) (a : ι → Sites 5) : Prop :=
  ∀ ⦃i j⦄, agree n (a i) (a j) → i = j

variable {n : ℕ} {a : ι → Sites 5} {J : ℝ}

lemma continuous_poly (n : ℕ) (a : ι → Sites 5) (c : ι → ℂ) : Continuous (poly n a c) :=
  continuous_finset_sum _ (fun _ _ => continuous_const.mul (char_continuous _ _))

lemma poly_mean (hn : 0 < n) (a : ι → Sites 5) (c : ι → ℂ) :
    (∫ u, poly n a c u ∂omega) = 0 := by
  unfold poly
  rw [integral_finset_sum _ (fun i _ =>
    (char_integrable n (-(a i).val)).const_mul (c i))]
  apply Finset.sum_eq_zero
  intro i _
  erw [integral_const_mul (c i) (char n (-(a i).val)), char_mean,
    kernel_trivial (by simpa using (a i).property) hn, mul_zero]

lemma poly_scale (n : ℕ) (a : ι → Sites 5) (c : ι → ℂ) (v : ℂ) :
    (fun u => v * poly n a c u) = poly n a (fun i => v*c i) := by
  funext u
  simp [poly, Finset.mul_sum, mul_assoc]

theorem poly_increment (hJ : 0 < J) (hn : 0 < n) (a : ι → Sites 5) (c : ι → ℂ)
    (m : Sites 5) :
    increment J m (poly n a c) =
    ∑ i, c i * (-(↑(rho 5 J ^ n):ℂ) * kernel n (m.val - (a i).val)) := by
  unfold poly
  rw [increment_sum hJ m Finset.univ (F := fun i u => c i * char n (-(a i).val) u)
    (fun _ => continuous_const.mul (char_continuous _ _))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [increment_const_mul, increment_character J m (a i) n hn]

lemma kernel_zero {m b : Sites 5} (h : ¬ agree n m b) : kernel n (m.val-b.val) = 0 := by
  have h1 : ¬ agree (n+1) m b := fun hh => h (hh.weaken (Nat.le_succ _))
  unfold agree at h h1
  rw [kernel, if_neg h1, if_neg h]

lemma kernel_one {m b : Sites 5} (h : agree (n+1) m b) : kernel n (m.val-b.val) = 1 :=
  if_pos h

lemma kernel_norm (n : ℕ) (q : ℤ) : ‖kernel n q‖ ≤ 1 := by
  unfold kernel
  split_ifs <;> norm_num

theorem Isolated.at_match (ha : Isolated n a) (hJ : 0 < J) (hn : 0 < n)
    (c : ι → ℂ) (m : Sites 5) (i : ι) (hi : agree n m (a i)) :
    increment J m (poly n a c) =
    c i * (-(↑(rho 5 J ^ n) : ℂ) * kernel n (m.val - (a i).val)) := by
  rw [poly_increment hJ hn, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  intro j _ hj
  have h : ¬ agree n m (a j) := fun h => hj (ha (h.symm.trans hi))
  rw [kernel_zero h,mul_zero,mul_zero]

theorem at_miss (hJ : 0 < J) (hn : 0 < n) (c : ι → ℂ) (m : Sites 5)
    (h : ∀ i, ¬ agree n m (a i)) : increment J m (poly n a c) = 0 := by
  rw [poly_increment hJ hn]
  exact Finset.sum_eq_zero fun i _ => by rw [kernel_zero (h i),mul_zero,mul_zero]

theorem Isolated.bound (ha : Isolated n a) (hJ : 0 < J) (hn : 0 < n)
    (c : ι → ℂ) (m : Sites 5) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ i, agree n m (a i) → ‖c i‖ ≤ R) :
    ‖increment J m (poly n a c)‖ ≤ rho 5 J ^ n * R := by
  have hp := pow_nonneg (ReturnBridge.rho_pos J).le n
  by_cases he : ∃ i, agree n m (a i)
  · obtain ⟨i,hi⟩ := he
    rw [ha.at_match hJ hn c m i hi, norm_mul,norm_mul,norm_neg,Complex.norm_of_nonneg hp,
      mul_comm]
    exact mul_le_mul (mul_le_of_le_one_right hp (kernel_norm _ _))
      (h i hi) (norm_nonneg _) hp
  rw [at_miss hJ hn c m (not_exists.mp he),norm_zero]
  exact mul_nonneg hp hr

theorem poly_continuous_coeff {X : Type*} [TopologicalSpace X] (n : ℕ) (a : ι → Sites 5)
    {c : X → ι → ℂ} (hc : ∀ i, Continuous (fun x => c x i)) (hJ : 0 < J) (hn : 0 < n)
    (m : Sites 5) : Continuous (fun x => increment J m (poly n a (c x))) := by
  simp_rw [poly_increment hJ hn]
  exact continuous_finset_sum _ (fun i _ => (hc i).mul continuous_const)

#print axioms poly_mean
#print axioms poly_increment
#print axioms Isolated.at_match
#print axioms Isolated.bound
end SparseSpectrum
