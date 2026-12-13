import SiteFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Simultaneous signs for a finite family of tests

A product of hyperbolic cosines bounds the exponential sum over all
sign assignments. Averaging that sum over the finite net gives a single
choice of signs for all tests. Each root contributes at most four
sines at any of the first three levels.
-/

open Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive

open Finset

def sign (s : Bool) : ℝ := if s then 1 else -1

@[simp] lemma abs_sign (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]

private lemma trial (t a : ℝ) (ha : |a| ≤ 4) :
    (∑ s : Bool, Real.exp (t * (sign s * a))) ≤ 2 * Real.exp (8*t^2) := by
  simp only [Fintype.sum_bool,sign,if_true,Bool.false_eq_true,if_false,one_mul,
    neg_one_mul,mul_neg]
  have h := Real.cosh_le_exp_half_sq (t*a)
  rw [Real.cosh_eq] at h
  have hh : (t*a)^2 / 2 ≤ 8*t^2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hs
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg t)]
  linarith [Real.exp_le_exp.mpr hh]

private lemma sign_total (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 4) (t : ℝ) :
    (∑ s : ι → Bool, Real.exp (t * ∑ i, sign (s i) * a i)) ≤
      Fintype.card (ι → Bool) * Real.exp ((Fintype.card ι:ℝ)*(8*t^2)) := by
  let F (i : ι) (b : Bool) := Real.exp (t * (sign b * a i))
  have he : (∑ s : ι → Bool, Real.exp (t * ∑ i, sign (s i) * a i)) =
      ∏ i, ∑ b, F i b := by
    rw [Fintype.prod_sum]
    simp only [mul_sum, Real.exp_sum,F]
  rw [he]
  refine (Finset.prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le))
    (fun i _ => trial t (a i) (ha i))).trans_eq ?_
  rw [prod_const, card_univ, mul_pow, Fintype.card_fun,Fintype.card_bool,Real.exp_nat_mul]
  push_cast
  rfl

private lemma choose_trial (a : X → ι → ℝ) (ha : ∀ x i, |a x i| ≤ 4) (t : ℝ) :
    ∃ s : ι → Bool, ∀ x, Real.exp (t * |∑ i, sign (s i) * a x i|) ≤
      2*(Fintype.card X:ℝ) * Real.exp ((Fintype.card ι:ℝ)*(8*t^2)) := by
  let V (s : ι → Bool) (x : X) := ∑ i, sign (s i) * a x i
  let Z (s : ι → Bool) (x : X) := Real.exp (t * V s x) + Real.exp (-t * V s x)
  let E := Real.exp ((Fintype.card ι:ℝ)*(8*t^2))
  have hb (x : X) : ∑ s, Z s x ≤ (Fintype.card (ι → Bool):ℝ) * E * 2 := by
    unfold Z V E
    rw [sum_add_distrib,mul_two]
    have ht := sign_total (a x) (ha x) (-t)
    rw [neg_sq] at ht
    exact add_le_add (sign_total (a x) (ha x) t) ht
  have ht : ∑ s, ∑ x, Z s x ≤ ∑ _ : ι → Bool, 2*(Fintype.card X:ℝ)*E := by
    rw [sum_comm]
    refine (sum_le_sum (fun x _ => hb x)).trans_eq ?_
    simp only [sum_const,card_univ,nsmul_eq_mul]
    ring
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le univ_nonempty ht
  refine ⟨s,fun x => ?_⟩
  have hp (u : X) (_ : u ∈ univ) : 0 ≤ Z s u := by unfold Z; positivity
  apply le_trans _ ((single_le_sum hp (mem_univ x)).trans hs)
  change Real.exp (t * |V s x|) ≤ _
  unfold Z
  rcases le_total 0 (V s x) with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Choose one sign vector for a polynomial-size collection of tests.
The power k bounds the cardinality of the net, including the level. -/
theorem choose_signs (a : X → ι → ℝ) (ha : ∀ x i, |a x i| ≤ 4)
    {N k : ℕ} (hN : 2 ≤ N) (hi : Fintype.card ι = N)
    (hX : Fintype.card X ≤ N^k) :
    ∃ s : ι → Bool, ∀ x, |∑ i, sign (s i) * a x i| ≤
      ((k:ℝ)+9)*√((N:ℝ)*Real.log N) := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hl := Real.log_pos (by linarith : (1:ℝ)<N)
  let t := √(Real.log N / N)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : (N:ℝ)*(8*t^2) = 8*Real.log N := by
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have ht1 : t*√((N:ℝ)*Real.log N) = Real.log N := by
    unfold t
    rw [← Real.sqrt_mul (by positivity),
      show Real.log N/N*((N:ℝ)*Real.log N) = Real.log N ^ 2 by field_simp,
      Real.sqrt_sq hl.le]
  obtain ⟨s,hs⟩ := choose_trial a ha t
  refine ⟨s,fun x => ?_⟩
  apply le_of_mul_le_mul_left _ ht
  rw [mul_left_comm t ((k:ℝ)+9),ht1, ← Real.exp_le_exp]
  refine (hs x).trans ?_
  rw [hi,ht2]
  have hx : (Fintype.card X:ℝ) ≤ (N:ℝ)^k := by exact_mod_cast hX
  calc
    _ ≤ (N:ℝ)*(N:ℝ)^k * Real.exp (8*Real.log N) := by gcongr
    _ = _ := by
      rw [show ((k:ℝ)+9)*Real.log N = Real.log N + k*Real.log N + 8*Real.log N by ring,
        Real.exp_add,Real.exp_add,Real.exp_log hp,Real.exp_nat_mul,Real.exp_log hp]

end SectionFive
