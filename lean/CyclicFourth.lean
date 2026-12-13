import CyclicBand

/-!
# Counting the fourth moment on a full cyclic group

Only the four-index relations survive the character average. The
integer magnitude bound excludes every spurious modular relation.
This argument uses the one-sign sum, so that the site count is needed
only on that set.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity SignedGrid
open AtomicMellin (Sites rho Units₅)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace CyclicModes

abbrev Quad (ι : Type*) := ι × ι × ι × ι
variable {N : ℕ} [NeZero N] {ι : Type*}

def defect (a : ι → Sites 5) (p : Quad ι) : ℤ :=
  (a p.2.2.1).val + (a p.2.2.2).val - ((a p.1).val + (a p.2.1).val)

def term (A : ι → ℂ) (p : Quad ι) : ℂ :=
  A p.1 * A p.2.1 * conj (A p.2.2.1) * conj (A p.2.2.2)

lemma term_bound {A : ι → ℂ} {R : ℝ} (hb : ∀ i, ‖A i‖ ≤ R) (p : Quad ι) :
    ‖term A p‖ ≤ R^4 := by
  simp only [term,norm_mul,Complex.norm_conj]
  rw [show R^4 = R*R*R*R by ring]
  have hr := (norm_nonneg _).trans (hb p.1)
  gcongr <;> apply hb

lemma orthogonal (k : ℤ) (hk : |(k:ℝ)| < (N:ℝ)) :
    (∑ x : ZMod N, mode k x) = if k = 0 then (N:ℂ) else 0 := by
  have h : (N:ℤ) ∣ k ↔ k=0 := by
    constructor
    · intro hd
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
        (by rw [Int.natAbs_natCast,← Int.ofNat_lt,Int.natCast_natAbs]; exact_mod_cast hk)
    simp_all
  rw [mean_mode,if_congr h rfl rfl]

variable [Fintype ι]

def oneSide (a : ι → Sites 5) (A : ι → ℂ) (x : ZMod N) :=
  ∑ i, A i * mode (-(a i).val) x

lemma fourth_expand (a : ι → Sites 5) (A : ι → ℂ) (x : ZMod N) :
    (↑(‖oneSide a A x‖^4):ℂ) =
    ∑ p : Quad ι, term A p * mode (defect a p) x := by
  have ha : ∀ z : ℂ, (↑(‖z‖^4):ℂ) = conj z * conj z * z * z := by
    intro z
    rw [show ‖z‖^4 = ‖z‖^2 * ‖z‖^2 by ring, Complex.ofReal_mul,Complex.sq_norm,
      ← Complex.mul_conj]
    ring
  rw [ha]
  simp only [oneSide,Fintype.sum_prod_type,map_sum,map_mul,← mode_neg,neg_neg,
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have h : mode (defect a (i,j,k,l)) x =
      mode (-(a i).val) x * mode (-(a j).val) x * mode (a k).val x * mode (a l).val x := by
    rw [IntegerBands.mode_add,IntegerBands.mode_add,IntegerBands.mode_add,defect]
    congr 1
    ring
  rw [h,term]
  ring

def energy (a : ι → Sites 5) :=
  ((Finset.univ : Finset (Quad ι)).filter
    (fun p => (a p.1).val + (a p.2.1).val = (a p.2.2.1).val + (a p.2.2.2).val)).card

lemma card_defect (a : ι → Sites 5) :
    ((Finset.univ : Finset (Quad ι)).filter (fun p => defect a p = 0)).card = energy a := by
  unfold energy
  congr 1
  ext p
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,defect,sub_eq_zero,eq_comm]

theorem fourth_bound {a : ι → Sites 5} {A : ι → ℂ} {R : ℝ}
    (ha : ∀ p, |(defect a p:ℝ)| < (N:ℝ))
    (hb : ∀ i, ‖A i‖ ≤ R) :
    (∑ x : ZMod N, ‖oneSide a A x‖^4) ≤ (N:ℝ) * energy a * R^4 := by
  have ht : (↑(∑ x : ZMod N, ‖oneSide a A x‖^4):ℂ) =
      ∑ p ∈ Finset.univ.filter (fun p => defect a p = 0), term A p * (N:ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [fourth_expand]
    rw [Finset.sum_comm,Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum,orthogonal _ (ha p),mul_ite,mul_zero]
  rw [← Complex.norm_of_nonneg (show 0 ≤ ∑ x : ZMod N, ‖oneSide a A x‖^4 by positivity),ht]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p ∈ Finset.univ.filter (fun p => defect a p = 0), R^4 * (N:ℝ) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (term_bound hb p) (by positivity)
    _ = _ := by rw [Finset.sum_const,card_defect,nsmul_eq_mul]; ring

/-- The late-site geometry supplied by the grid construction. -/
structure Late (n : ℕ) (M : ℝ) (a : ι → Sites 5) : Prop where
  depth : 0 < n
  large : 100 ≤ M
  room : 4*M < (5:ℝ)^n
  size : ∀ i, M/6 ≤ |((a i).val:ℝ)| ∧ |((a i).val:ℝ)| ≤ 3*M/2
  distinct : SparseSpectrum.Isolated n (RieszDigits.both a)
  sparse : energy a ≤ 4 * (Fintype.card ι)^2

namespace Late
variable {n : ℕ} {M : ℝ} {a : ι → Sites 5} (s : Late n M a)
include s

lemma positive : 0 < M := by linarith [s.large]

lemma no_alias (p : Quad ι) : |(defect a p:ℝ)| < ((5^(n+1):ℕ):ℝ) := by
  have h := s.room
  rw [defect]
  push_cast
  rw [pow_succ]
  have hl := fun i => abs_le.mp (s.size i).2
  rw [abs_lt]
  constructor <;> linarith [hl p.1,hl p.2.1,hl p.2.2.1,hl p.2.2.2,s.large]

theorem real_fourth {A : ι → ℂ} {R : ℝ} (hb : ∀ i, ‖A i‖ ≤ R) :
    (∑ x : Residue n, (-2*(oneSide a A x).re)^4) ≤
      ((5^(n+1):ℕ):ℝ) * (64*(Fintype.card ι:ℝ)^2 * R^4) := by
  calc
    _ ≤ ∑ x : Residue n, (16:ℝ) * ‖oneSide a A x‖^4 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_pow,← Even.pow_abs (by decide : Even 4) (oneSide a A x).re]
      norm_num
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 4)
        (by norm_num : (0:ℝ) ≤ 16)
    _ = 16 * ∑ x : Residue n, ‖oneSide a A x‖^4 := (Finset.mul_sum _ _ _).symm
    _ ≤ 16 * (((5^(n+1):ℕ):ℝ) * energy a * R^4) :=
      mul_le_mul_of_nonneg_left (fourth_bound s.no_alias hb) (by norm_num)
    _ ≤ 16 * (((5^(n+1):ℕ):ℝ) * (4*(Fintype.card ι:ℝ)^2) * R^4) := by
      gcongr
      exact_mod_cast s.sparse
    _ = _ := by ring

end Late
#print axioms fourth_bound
#print axioms Late.real_fourth
end CyclicModes
