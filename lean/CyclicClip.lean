import CyclicFourth

/-!
# Clipping the cyclic polynomial

The loss at a single frequency is bounded by the normalized L¹ loss.
The fourth-moment bound controls that loss by 64 n² R⁴ / t³.
We record the whole error as a function before restoring just the
signed sites.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity SignedGrid
open RieszDigits (both Hermitian)
open AtomicMellin (Sites rho Units₅)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace CyclicModes

def clip (t x : ℝ) := max (-t) (min t x)

lemma clip_bound {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |clip t x| ≤ t :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self ht) (min_le_left _ _)⟩

lemma clip_error {t : ℝ} (ht : 0 < t) (x : ℝ) : |x - clip t x| ≤ x^4/t^3 := by
  by_cases hh : |x| ≤ t
  · obtain ⟨hl,hu⟩ := abs_le.mp hh
    rw [clip,min_eq_right hu,max_eq_right hl,sub_self,abs_zero]
    positivity
  have h := lt_of_not_ge hh
  have hx : |x - clip t x| ≤ |x| := by
    rcases lt_or_ge x 0 with hl|hl
    · rw [abs_of_neg hl] at h
      rw [clip,min_eq_right (by linarith : x ≤ t),max_eq_left (by linarith),
        abs_of_neg (by linarith),abs_of_neg hl]
      linarith
    rw [abs_of_nonneg hl] at h
    rw [clip,min_eq_left h.le,max_eq_right (neg_le_self ht.le),abs_of_pos (by linarith),
      abs_of_nonneg hl]
    linarith
  apply hx.trans
  rw [le_div_iff₀ (by positivity : 0 < t^3),← Even.pow_abs (by decide : Even 4) x, pow_succ' |x| 3]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h.le _) (abs_nonneg _)

def cost (p : ℕ) (R t : ℝ) := 64*(p:ℝ)^2*R^4 / t^3

variable {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
variable {n : ℕ} {M J R t : ℝ} {a : ι → Sites 5} {A : ι × Bool → ℂ}

def raw (a : ι → Sites 5) (A : ι × Bool → ℂ) (x : ZMod N) : ℂ :=
  ↑(-2*(oneSide a (fun i => A (i,true)) x).re : ℝ)

def clipped (a : ι → Sites 5) (A : ι × Bool → ℂ) (t : ℝ) (x : ZMod N) : ℂ :=
  ↑(clip t (raw a A x).re)

def loss (a : ι → Sites 5) (A : ι × Bool → ℂ) (t : ℝ) (x : ZMod N) :=
  raw a A x - clipped a A t x

lemma raw_expand (a : ι → Sites 5) (hh : Hermitian A) (x : ZMod N) :
    raw a A x = ∑ i, -A i * mode (-(both a i).val) x := by
  rw [raw,neg_mul,Complex.ofReal_neg,oneSide,Complex.re_sum,Finset.mul_sum,
    Complex.ofReal_sum,← Finset.sum_neg_distrib,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,hh i]
  change _ = -A (i,true) * mode (-(a i).val) x + -conj (A (i,true)) * mode (-(-(a i).val)) x
  rw [mode_neg (-(a i).val),neg_mul,neg_mul,← map_mul,← neg_add,Complex.add_conj,
    Complex.ofReal_mul,Complex.ofReal_ofNat]

lemma coeff_raw (a : ι → Sites 5) (hh : Hermitian A) (k : ℤ) :
    coeff (N:=N) (raw a A) k =
      ∑ i, if (N:ℤ) ∣ k - (both a i).val then -A i else 0 := by
  rw [coeff]
  simp_rw [raw_expand a hh, Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,mul_comm (mode (-(both a i).val) _),mode_mul, ← Finset.mul_sum,
    mean_mode]
  split_ifs
  · exact mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne N)
  simp

lemma raw_miss (hh : Hermitian A) (m : Sites 5)
    (hm : ∀ i, ¬agree n m (both a i)) :
    coeff (N:=5^(n+1)) (raw a A) m.val = 0 := by
  rw [coeff_raw a hh]
  refine Finset.sum_eq_zero fun i _ => if_neg ?_
  intro h
  push_cast at h
  exact hm i (agree.weaken (show agree (n+1) m (both a i) from h) (Nat.le_succ _))

lemma raw_match (s : Late n M a) (hh : Hermitian A) (i : ι × Bool) :
    coeff (N:=5^(n+1)) (raw a A) (both a i).val = -A i := by
  rw [coeff_raw a hh,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  intro j _ hji
  apply if_neg
  intro h
  push_cast at h
  exact hji (s.distinct (i:=i) (j:=j)
    (agree.weaken (show agree (n+1) (both a i) (both a j) from h) (Nat.le_succ _))).symm

lemma clipped_real (a : ι → Sites 5) (A : ι × Bool → ℂ) (t : ℝ) (x : ZMod N) :
    conj (clipped a A t x) = clipped a A t x := Complex.conj_ofReal _

lemma clipped_bound (a : ι → Sites 5) (A : ι × Bool → ℂ) (ht : 0 ≤ t) (x : ZMod N) :
    ‖clipped a A t x‖ ≤ t := by
  rw [clipped,Complex.norm_real,Real.norm_eq_abs]
  exact clip_bound ht _

lemma loss_real (a : ι → Sites 5) (A : ι × Bool → ℂ) (t : ℝ) (x : ZMod N) :
    conj (loss a A t x) = loss a A t x := by simp only [loss,raw,clipped,map_sub,Complex.conj_ofReal]

theorem loss_bound (s : Late n M a) (hA : ∀ i, ‖A i‖ ≤ R) (ht : 0 < t) (k : ℤ) :
    ‖coeff (N:=5^(n+1)) (loss a A t) k‖ ≤ cost (Fintype.card ι) R t := by
  apply (coeff_bound _ _).trans
  let W := fun x : Residue n => (-2*(oneSide a (fun i => A (i,true)) x).re)^4
  have h : ∀ x : Residue n, ‖loss a A t x‖ ≤ W x / t^3 := by
    intro x
    rw [loss,clipped,raw,Complex.ofReal_re, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact clip_error ht _
  rw [div_le_iff₀ (by positivity : (0:ℝ) < ((5^(n+1):ℕ):ℝ))]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun x _ => h x).trans
  rw [← Finset.sum_div,cost,div_mul_eq_mul_div,mul_comm _ ((5^(n+1):ℕ):ℝ)]
  exact div_le_div_of_nonneg_right (s.real_fourth (fun i => hA (i,true))) (by positivity)

variable {X : Type*} [TopologicalSpace X] {B : X → ι × Bool → ℂ}

lemma raw_continuous (a : ι → Sites 5) (h : ∀ i, Continuous (fun z => B z i))
    (x : ZMod N) : Continuous (fun z => raw a (B z) x) := by
  apply Complex.continuous_ofReal.comp
  apply Continuous.const_mul
  apply Complex.continuous_re.comp
  exact continuous_finset_sum _ fun i _ => (h (i,true)).mul continuous_const

lemma clipped_continuous (a : ι → Sites 5) (h : ∀ i, Continuous (fun z => B z i))
    (t : ℝ) (x : ZMod N) : Continuous (fun z => clipped a (B z) t x) :=
  Complex.continuous_ofReal.comp (continuous_const.max
    (continuous_const.min (Complex.continuous_re.comp (raw_continuous a h x))))

lemma loss_continuous (a : ι → Sites 5) (h : ∀ i, Continuous (fun z => B z i))
    (t : ℝ) (x : ZMod N) : Continuous (fun z => loss a (B z) t x) :=
  (raw_continuous a h x).sub (clipped_continuous a h t x)

#print axioms raw_match
#print axioms raw_miss
#print axioms loss_bound
#print axioms loss_continuous
end CyclicModes
