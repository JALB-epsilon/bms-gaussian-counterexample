import EnvelopeSeries

/-!
# Basic envelope estimates and the adjacent-level identity

The peak at level ℓ is the larger of the two normalized branches.
It equals the positive branch evaluated at the absolute frequency
and divided by the full denominator. Its ratio between neighboring
levels is exactly the ratio used in Section 7.
-/

open Set Filter Real
open SectionSeven
open SectionNine (dyad Window Profile Symbol ScaledAt)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


def orientation (ξ : ℝ) : Bool := decide (0 ≤ ξ)

def peak (ℓ : ℕ) (ξ : ℝ) : ℝ :=
  branch S.W S.v ℓ true |ξ| / envelope S.W S.v ξ

def fraction (ℓ : ℕ) (τ : Bool) (ξ : ℝ) : ℝ :=
  branch S.W S.v ℓ τ ξ / envelope S.W S.v ξ

lemma orientation_eq (ξ : ℝ) : SectionNine.sign (orientation ξ) * ξ = |ξ| := by
  by_cases h : 0 ≤ ξ
  · simp [orientation,h,SectionNine.sign,abs_of_nonneg h]
  · simp [orientation,h,SectionNine.sign,abs_of_neg (lt_of_not_ge h)]

lemma oriented_branch (ℓ : ℕ) (ξ : ℝ) :
    branch S.W S.v ℓ (orientation ξ) ξ = branch S.W S.v ℓ true |ξ| := by
  rw [branch,branch,show SectionNine.sign true = 1 by rfl,mul_one]
  congr 2
  rw [← orientation_eq ξ]
  ring

lemma branch_pos (ℓ : ℕ) (τ : Bool) (ξ : ℝ) :
    0 < branch S.W S.v ℓ τ ξ := mul_pos (S.W_pos ℓ) (Real.exp_pos _)

lemma branch_le_envelope (ℓ : ℕ) (τ : Bool) (ξ : ℝ) :
    branch S.W S.v ℓ τ ξ ≤ envelope S.W S.v ξ := by
  have hp (j : ℕ) : 0 ≤ ∑ σ : Bool, branch S.W S.v j σ ξ :=
    Finset.sum_nonneg fun _ _ => (S.branch_pos _ _ _).le
  exact le_trans (Finset.single_le_sum (f := fun σ => branch S.W S.v ℓ σ ξ)
    (fun σ _ => (S.branch_pos _ _ _).le) (Finset.mem_univ τ))
    ((S.envelope_summable ξ).le_tsum ℓ (fun j _ => hp j))

lemma envelope_pos (ξ : ℝ) : 0 < envelope S.W S.v ξ :=
  (S.branch_pos 0 true ξ).trans_le (S.branch_le_envelope 0 true ξ)

lemma envelope_even (ξ : ℝ) : envelope S.W S.v (-ξ) = envelope S.W S.v ξ := by
  refine tsum_congr fun ℓ => ?_
  simp only [Fintype.sum_bool,branch,SectionNine.sign,ite_true,Bool.false_eq_true,
    if_false,mul_one,mul_neg,neg_mul,neg_neg,add_comm]

/-- The first branch alone bounds the denominator from below. -/
theorem envelope_lower (ξ : ℝ) :
    1/2 * Real.exp (2*π*S.v 0*|ξ|) ≤ envelope S.W S.v ξ := by
  refine le_trans ?_ (S.branch_le_envelope 0 (orientation ξ) ξ)
  rw [S.oriented_branch,branch,show SectionNine.sign true = 1 by rfl,mul_one,S.W_zero]
  exact mul_le_mul_of_nonneg_right (by linarith [Wstar_one]) (Real.exp_pos _).le

/-- Every unshifted logarithmic slope is at most 2π vInf in magnitude. -/
theorem envelope_deriv (ξ : ℝ) (i : ℕ) :
    |iteratedDeriv i (envelope S.W S.v) ξ| ≤
      (2*π*S.vInf)^i * envelope S.W S.v ξ := by
  have hv := S.vInf_pos
  rw [← S.series_envelope,S.series_iterated,S.series_envelope]
  have hs := (S.slice_summable 0 i ξ).norm
  have h := (S.envelope_summable ξ).mul_left ((2*π*S.vInf)^i)
  rw [series,← Real.norm_eq_abs,envelope,← (S.envelope_summable ξ).tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ?_ h)
  intro ℓ
  rw [slice,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_pow,S.slope_zero_abs,S.tilted_zero,
    abs_of_pos (S.branch_pos _ _ _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by have := S.v_pos ℓ; positivity)
    (mul_le_mul_of_nonneg_left (S.v_le_limit ℓ) (by positivity)) i) (S.branch_pos _ _ _).le

theorem P_sum (ξ : ℝ) : HasSum (fun ℓ => ∑ τ : Bool, P S.W S.v ℓ τ ξ) 1 := by
  have hs : HasSum (fun ℓ => ∑ τ : Bool, branch S.W S.v ℓ τ ξ)
      (envelope S.W S.v ξ) := (S.envelope_summable ξ).hasSum
  have hh := Complex.hasSum_ofReal.mpr (hs.div_const (envelope S.W S.v ξ))
  simpa only [P,Finset.sum_div,div_self (S.envelope_pos ξ).ne',Complex.ofReal_one,
    Complex.ofReal_sum] using hh

lemma peak_pos (ℓ : ℕ) (ξ : ℝ) : 0 < S.peak ℓ ξ :=
  div_pos (S.branch_pos _ _ _) (S.envelope_pos _)

lemma peak_le_one (ℓ : ℕ) (ξ : ℝ) : S.peak ℓ ξ ≤ 1 := by
  rw [peak,←S.oriented_branch]
  exact (div_le_one (S.envelope_pos ξ)).mpr (S.branch_le_envelope _ _ _)

lemma fraction_pos (ℓ : ℕ) (τ : Bool) (ξ : ℝ) : 0 < S.fraction ℓ τ ξ :=
  div_pos (S.branch_pos _ _ _) (S.envelope_pos _)

lemma fraction_oriented (ℓ : ℕ) (ξ : ℝ) :
    S.fraction ℓ (orientation ξ) ξ = S.peak ℓ ξ := by rw [fraction,peak,S.oriented_branch]

lemma fraction_opposite (ℓ : ℕ) (ξ : ℝ) :
    S.fraction ℓ (!(orientation ξ)) ξ =
      S.peak ℓ ξ * Real.exp (-(4*π*S.v ℓ*|ξ|)) := by
  have hτ : SectionNine.sign (!(orientation ξ)) = -SectionNine.sign (orientation ξ) := by
    cases orientation ξ <;> simp [SectionNine.sign]
  rw [fraction,peak,branch,branch,hτ,show SectionNine.sign true = 1 by rfl,
    mul_one,div_mul_eq_mul_div,mul_assoc (S.W ℓ),← Real.exp_add]
  congr 3
  rw [← orientation_eq ξ]
  ring

lemma fraction_le_peak (ℓ : ℕ) (τ : Bool) (ξ : ℝ) : S.fraction ℓ τ ξ ≤ S.peak ℓ ξ := by
  by_cases ht : τ = orientation ξ
  · exact ht ▸ (S.fraction_oriented _ _).le
  have he : τ = !(orientation ξ) := by
    cases h : orientation ξ <;> cases τ <;> simp_all
  rw [he,S.fraction_opposite]
  apply mul_le_of_le_one_right (S.peak_pos ℓ ξ).le
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by have := S.v_pos ℓ; positivity)

lemma fraction_tilted (c : ℝ) (ℓ : ℕ) (τ : Bool) (ξ : ℝ) :
    S.fraction ℓ τ ξ * S.series c 0 ξ = S.tilted c ℓ τ ξ := by
  rw [fraction,S.series_zero,S.tilted_eq,←mul_assoc,
    div_mul_cancel₀ _ (S.envelope_pos ξ).ne']

lemma series_pos (c ξ : ℝ) : 0 < S.series c 0 ξ := by
  rw [S.series_zero]
  exact mul_pos (S.envelope_pos ξ) (Real.exp_pos _)

/-- The adjacent peak ratio is one exactly at the crossing frequency kℓ. -/
theorem peak_succ (ℓ : ℕ) (ξ : ℝ) :
    S.peak (ℓ+1) ξ = S.peak ℓ ξ * Real.exp (S.loss ℓ * (|ξ|/S.k ℓ - 1)) := by
  rw [peak,peak,branch,branch,show SectionNine.sign true = 1 by rfl,mul_one,S.W_succ,
    S.v_succ,increment,div_mul_eq_mul_div,mul_assoc (S.W ℓ),mul_assoc (S.W ℓ),
    ←Real.exp_add,←Real.exp_add]
  congr 3
  have hk := S.k_pos ℓ
  field_simp
  ring

end SectionFive.Scale
