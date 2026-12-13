import SiteDensity

/-!
# Uniform convergence and the lower bound for the density

The clipping height is a geometric sequence. For all sufficiently large
N its total contribution, including coefficient restoration, is at most
3/8. The three initial products cost at most another 3/8.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity
open AtomicMellin (Sites rho Units₅ step)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionFive.Scale
variable (S : Scale)

def ratio : ℝ := (2:ℝ)^(-(1/100):ℝ)

lemma ratio_pos : 0 < ratio := by unfold ratio; positivity
lemma ratio_lt : ratio < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

lemma height_pos (ℓ : ℕ) : 0 < S.clipHeight ℓ :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (S.n_pos ℓ)) _

lemma height_le (ℓ : ℕ) : S.clipHeight ℓ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (S.n_one ℓ) (by norm_num)

lemma height_expansion (ℓ : ℕ) :
    S.clipHeight ℓ = (S.N:ℝ)^(-(1/100):ℝ) * ratio^ℓ := by
  rw [clipHeight,S.n_real, Real.mul_rpow (by positivity) (by positivity), mul_comm,
    ratio, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2), mul_comm (ℓ:ℝ)]

lemma height_summable : Summable S.clipHeight := by
  simp_rw [show S.clipHeight = fun ℓ => _ from funext S.height_expansion]
  exact (summable_geometric_of_lt_one ratio_pos.le ratio_lt).mul_left _

/-- All threshold conditions here depend on N alone. -/
structure LargeDensity : Prop where
  reserve : (10:ℝ)^20 ≤ (S.N:ℝ)^(1/1000:ℝ)
  logarithm : Real.log S.N ≤ (S.N:ℝ)^(1/1000:ℝ)
  tail : 42*((S.N:ℝ)^(-(1/100):ℝ) * (1-ratio)⁻¹) ≤ 3/8

theorem eventually_largeDensity : ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N → S.LargeDensity := by
  have hr := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).bound
    (by norm_num : (0:ℝ)<1)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/100)).mul_const ((1-ratio)⁻¹)
  have hu := ht.const_mul (42:ℝ)
  have hh := hu.eventually (gt_mem_nhds (by norm_num : (42:ℝ)*(0*(1-ratio)⁻¹) < 3/8))
  obtain ⟨N₀,h⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually ((hr.eventually (eventually_ge_atTop (10^20))).and
      (hl.and hh)))
  refine ⟨N₀,fun S hn => ?_⟩
  obtain ⟨hp,hq,ht⟩ := h S.N hn
  refine ⟨hp,?_,le_of_lt ht⟩
  simpa [Real.norm_eq_abs,abs_of_pos S.log_pos,abs_of_nonneg (Real.rpow_nonneg
    (Nat.cast_nonneg S.N) _)] using hq

namespace LargeDensity
variable {S : Scale} (h : S.LargeDensity)
include h

lemma absorb {x C a b : ℝ} (hx : (S.N:ℝ) ≤ x) (hc : C ≤ 10^20)
    (hab : 1/1000 + a ≤ b) : C*x^a ≤ x^b := by
  have hp : 0 < x := S.real_pos.trans_le hx
  have he := h.reserve.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hx (by norm_num))
  apply (mul_le_mul_of_nonneg_right (hc.trans he) (Real.rpow_nonneg hp.le a)).trans
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [S.real_large]) hab

lemma absorb_constant {x C b : ℝ} (hx : (S.N:ℝ) ≤ x) (hc : C ≤ 10^20)
    (hb : 1/1000 ≤ b) : C ≤ x^b := by
  simpa using h.absorb (a:=0) hx hc (by simpa using hb)

lemma tail_sum : (∑' ℓ, 42 * S.clipHeight ℓ) ≤ 3/8 := by
  simp_rw [S.height_expansion]
  rw [tsum_mul_left,tsum_mul_left,tsum_geometric_of_lt_one ratio_pos.le ratio_lt]
  exact h.tail

end LargeDensity

def lateRadius (ℓ : ℕ) := 16 * (S.n ℓ:ℝ)^(-(78/100):ℝ)

lemma cost_formula (ℓ : ℕ) :
    CyclicModes.cost (S.n ℓ) (S.lateRadius ℓ) (S.clipHeight ℓ) =
      (64*16^4:ℝ) * (S.n ℓ:ℝ)^(-(109/100):ℝ) := by
  have hp : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos ℓ)
  rw [CyclicModes.cost,lateRadius,clipHeight,mul_pow,
    ← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_natCast (S.n ℓ:ℝ) 2]
  rw [show -(109/100:ℝ) = (2:ℕ) + (-(78/100:ℝ))*(4:ℕ) - (-(1/100:ℝ))*(3:ℕ) by norm_num,
    Real.rpow_sub hp,Real.rpow_add hp]
  ring

lemma cost_bound (h : S.LargeDensity) (ℓ : ℕ) :
    CyclicModes.cost (S.n ℓ) (S.lateRadius ℓ) (S.clipHeight ℓ) ≤ S.clipHeight ℓ/(S.n ℓ:ℝ) := by
  have hp : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos ℓ)
  rw [S.cost_formula,div_eq_mul_inv (S.clipHeight ℓ),clipHeight,← Real.rpow_neg_one,← Real.rpow_add hp]
  exact h.absorb (by exact_mod_cast S.n_large ℓ) (by norm_num) (by norm_num)

lemma cost_le (h : S.LargeDensity) (ℓ : ℕ) :
    CyclicModes.cost (S.n ℓ) (S.lateRadius ℓ) (S.clipHeight ℓ) ≤ 1/(S.n ℓ:ℝ) :=
  (S.cost_bound h ℓ).trans (div_le_div_of_nonneg_right (S.height_le ℓ) (by positivity))

def shortDeficit (ℓ : ℕ) : ℝ := if ℓ < 3 then 1/8 else 0

lemma short_summable : Summable shortDeficit :=
  summable_of_ne_finset_zero (s:=Finset.range 3) fun ℓ h => by
    simp [shortDeficit, Finset.mem_range.mpr.mt h]

lemma short_sum : (∑' ℓ, shortDeficit ℓ) = 3/8 := by
  rw [tsum_eq_sum (s:=Finset.range 3) (fun ℓ h => by
    simp [shortDeficit,Finset.mem_range.mpr.mt h])]
  norm_num [Finset.sum_range_succ,shortDeficit]

theorem valid_of_bounds {f : ℕ → Layer} (h : S.LargeDensity)
    (hc : ∀ ℓ, Continuous (f ℓ)) (hr : ∀ ℓ u, conj (f ℓ u) = f ℓ u)
    (hm : ∀ ℓ, (∫ u, f ℓ u ∂omega) = 0)
    (he : ∀ ℓ ≤ 2, ∀ u, -(1/8) ≤ (f ℓ u).re)
    (hl : ∀ ℓ, 3 ≤ ℓ → ∀ u, ‖f ℓ u‖ ≤ 42*S.clipHeight ℓ) : Valid f := by
  have hs := S.height_summable.mul_left 42
  refine ⟨hc,hr,hm,?_,?_⟩
  · choose B hB using fun ℓ => isCompact_univ.exists_bound_of_continuousOn (hc ℓ).continuousOn
    let C := fun ℓ => if ℓ < 3 then B ℓ else 0
    have hC : Summable C := summable_of_ne_finset_zero (s:=Finset.range 3) fun ℓ h => by
      simp [C,Finset.mem_range.mpr.mt h]
    refine ⟨_,hC.add hs,fun ℓ u => ?_⟩
    by_cases he : ℓ < 3
    · exact (hB ℓ u (Set.mem_univ _)).trans (by simp [C,he,(S.height_pos ℓ).le])
    simpa [C,he] using hl ℓ (le_of_not_gt he) u
  refine ⟨_,short_summable.add hs,?_,fun ℓ u => ?_⟩
  · rw [short_summable.tsum_add hs,short_sum]
    linarith [h.tail_sum]
  by_cases hℓ : ℓ < 3
  · have hl := he ℓ (by omega) u
    simp only [shortDeficit, if_pos hℓ]
    linarith [S.height_pos ℓ]
  have hu := (Complex.abs_re_le_norm (f ℓ u)).trans (hl ℓ (le_of_not_gt hℓ) u)
  simpa [shortDeficit,hℓ] using (abs_le.mp hu).1

#print axioms eventually_largeDensity
#print axioms cost_bound
#print axioms valid_of_bounds
end SectionFive.Scale
