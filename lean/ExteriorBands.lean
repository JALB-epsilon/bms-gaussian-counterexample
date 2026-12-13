import ExteriorRate

/-!
# The exterior contribution to the discrete equation

The zero mode is Wstar divided by the envelope at zero, up to a
vanishing tail of inverse squares. Every nonzero mode is dominated by
N^(-100) times an absolutely summable sequence. These estimates are
uniform in the displacement parameter.
-/
open Set Real Complex Filter MeasureTheory
open SectionNine UnitDensity IntegerBands
open SectionFive (Scale)
open AtomicMellin (Sites rho Units₅ step padicZ displacement siteWeight)
open scoped AtomicMellin Topology ComplexConjugate ContDiff
noncomputable section
namespace SectionSeven

namespace ExteriorRate
local instance : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal
variable {S : Scale} {s : S.Signs} {J : ℝ} {δ : S.Shift}

open Classical in
def entry (S : Scale) (s : S.Signs) (J : ℝ) (δ : S.Shift) (k : ℤ) (m : Sites 5) : ℂ :=
  if owner (S.tree s) m = none then outside (S.eta s J δ) J S.U (envelope S.W S.v) m k else 0

lemma entry_bound (h : S.DensityInputs J δ) (hs : S.Balanced s) (k : ℤ) (m : Sites 5) :
    ‖entry S s J δ k m‖ ≤ w m * (magnitude * Real.exp (-(gain S * |(k:ℝ)|))) := by
  unfold entry
  split
  · next he => exact point_bound h hs he _
  rw [norm_zero]
  exact mul_nonneg (w_nonneg m) (mul_nonneg magnitude_pos.le (Real.exp_pos _).le)

lemma entry_summable (h : S.DensityInputs J δ) (hs : S.Balanced s) (k : ℤ) :
    Summable (entry S s J δ k) :=
  Summable.of_norm_bounded (w_sum.1.mul_right _) (entry_bound h hs k)

lemma nonzero (h : S.DensityInputs J δ) (hs : S.Balanced s) {k : ℤ} (hk : k ≠ 0) :
    ‖outsideSum S s J δ k‖ ≤ (30*magnitude/(S.N:ℝ)^100) * decay k := by
  apply (norm_tsum_le_tsum_norm (entry_summable h hs k).norm).trans
  apply ((entry_summable h hs k).norm.tsum_le_tsum (entry_bound h hs k)
    (w_sum.1.mul_right _)).trans
  rw [tsum_mul_right]
  have hp := magnitude_pos
  apply (mul_le_mul w_sum.2 (mul_le_mul_of_nonneg_left (nonzero_decay h hk) hp.le)
    (by positivity) (by norm_num)).trans_eq
  ring

lemma small_entry (h : S.DensityInputs J δ) (hs : S.Balanced s) (m : Sites 5)
    (hm : |(m.val:ℝ)| < S.M 0/10) :
    entry S s J δ 0 m = siteWeight m / (envelope S.W S.v 0:ℂ) := by
  have hx : owner (S.tree s) m = none := by
    refine (owner_none _ _).mpr fun ℓ i he => ?_
    have hy : S.M ℓ/10 ≤ |(m.val:ℝ)| := (S.tree s).outer_large he
    exact hm.not_ge ((div_le_div_of_nonneg_right (S.M_increases.monotone (Nat.zero_le ℓ))
      (by norm_num)).trans hy)
  rw [entry,if_pos hx,outside]
  change ContinuousMellin.twist (0:ℤ) S.U / (envelope S.W S.v (0:ℤ):ℂ) *
    (siteWeight m * cexp (ContinuousMellin.s J (step 5 J) (0:ℤ) *
    S.displacementAt s J δ m)) = _
  rw [h.small hs m hm]
  simp [ContinuousMellin.twist,div_eq_mul_inv,mul_comm]

lemma constant_bound (S : Scale) (m : Sites 5) :
    ‖siteWeight m / (envelope S.W S.v 0:ℂ)‖ ≤ w m * 2 := by
  have he := S.envelope_lower 0
  simp only [abs_zero,mul_zero,Real.exp_zero,mul_one] at he
  rw [norm_div,w_norm,Complex.norm_of_nonneg (S.envelope_pos 0).le,div_le_iff₀ (S.envelope_pos 0)]
  nlinarith [mul_le_mul_of_nonneg_left he (w_nonneg m)]

lemma error_bound (h : S.DensityInputs J δ) (hs : S.Balanced s) (m : Sites 5) :
    ‖entry S s J δ 0 m - siteWeight m / (envelope S.W S.v 0:ℂ)‖ ≤ w m * (magnitude+2) := by
  apply (norm_sub_le _ _).trans
  rw [mul_add]
  apply add_le_add _ (constant_bound S m)
  simpa using entry_bound h hs 0 m

def fringe (S : Scale) := {m : Sites 5 | S.M 0/10 ≤ |(m.val:ℝ)|}

lemma scale_lower (S : Scale) : (S.N:ℝ)^100 ≤ S.M 0 := by
  rw [S.M_zero]
  exact (pow_le_pow_right₀ (by linarith [S.real_large] : 1 ≤ (S.N:ℝ))
    (by decide : 100 ≤ 2000)).trans S.d_power.1

lemma fringe_tail (S : Scale) :
    Summable (fun i : fringe S => w i) ∧
      (∑' i : fringe S, w i) ≤ 300/(S.N:ℝ)^100 := by
  have hm : 10 ≤ S.M 0 := by
    have hn := S.real_large
    exact le_trans (by linarith : (10:ℝ) ≤ S.N)
      ((le_self_pow₀ (by linarith) (by decide : (100:ℕ) ≠ 0)).trans (scale_lower S))
  have he := SectionSix.inverseSquare_tail (fun i : fringe S => (i.val.val:ℝ))
    (fun i => i.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
    (show (0:ℝ)<1 by norm_num) (show 0 < S.M 0/10 by linarith)
    (fun i => by linarith [abs_nonneg (i.val.val:ℝ)])
    (fun i => by have ht : S.M 0/10 ≤ |(i.val.val:ℝ)| := i.property; linarith)
    (fun i => i.property)
  refine ⟨he.1,he.2.trans ?_⟩
  have hn := S.real_pos
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith [scale_lower S]

lemma zero (h : S.DensityInputs J δ) (hs : S.Balanced s) :
    ‖outsideSum S s J δ 0 - (Scale.Wstar:ℂ)/(envelope S.W S.v 0:ℂ)‖ ≤
      300*(magnitude+2)/(S.N:ℝ)^100 := by
  let F := fun m => entry S s J δ 0 m - siteWeight m/(envelope S.W S.v 0:ℂ)
  have hc : Summable (fun m : Sites 5 => siteWeight m/(envelope S.W S.v 0:ℂ)) :=
    Summable.of_norm_bounded (w_sum.1.mul_right 2) (constant_bound S)
  have he : outsideSum S s J δ 0 - (Scale.Wstar:ℂ)/(envelope S.W S.v 0:ℂ) =
      ∑' m, F m := by
    unfold F
    rw [(entry_summable h hs 0).tsum_sub hc,tsum_div_const,Scale.Wstar,Complex.ofReal_tsum]
    rfl
  have hu : Function.support F ⊆ fringe S := by
    intro m hm
    by_contra hn
    exact hm (sub_eq_zero.mpr (small_entry h hs m (lt_of_not_ge hn)))
  rw [he,← tsum_subtype_eq_of_support_subset hu]
  have hb := (fringe_tail S).1.mul_right (magnitude+2)
  have hf : Summable (fun i : fringe S => F i) :=
    Summable.of_norm_bounded hb (fun i : fringe S => error_bound h hs i)
  apply (norm_tsum_le_tsum_norm hf.norm).trans
  apply (hf.norm.tsum_le_tsum (fun i : fringe S => error_bound h hs i) hb).trans
  rw [tsum_mul_right]
  apply (mul_le_mul_of_nonneg_right (fringe_tail S).2 (by linarith [magnitude_pos] :
    (0:ℝ) ≤ magnitude+2)).trans_eq
  ring

end ExteriorRate

open ExteriorRate

def exteriorConstant := bandConstant * (300*(magnitude+2)) * (∑' k : ℤ, decay k)

theorem exteriorConstant_nonneg : 0 ≤ exteriorConstant :=
  mul_nonneg (mul_nonneg bandConstant_pos.le (by have := magnitude_pos; positivity))
    (tsum_nonneg fun _ => (decay_pos _).le)

theorem outside_bands {S : Scale} {s : S.Signs} {J : ℝ} {δ : S.Shift}
    (h : S.DensityInputs J δ) (hs : S.Balanced s) :
    BandBound partition (exteriorConstant/(S.N:ℝ)^100)
      (outsideSum S s J δ - fun k => if k = 0 then
        (Scale.Wstar:ℂ)/(envelope S.W S.v 0:ℂ) else 0) := by
  let F := outsideSum S s J δ - fun k => if k = 0 then
    (Scale.Wstar:ℂ)/(envelope S.W S.v 0:ℂ) else 0
  let C := 300*(magnitude+2)/(S.N:ℝ)^100
  have hC : 0 ≤ C := by have := magnitude_pos; unfold C; positivity
  have hf (j : ℤ) : ‖F j‖ ≤ C * decay j := by
    by_cases he : j = 0
    · subst j
      simpa [F,C,decay] using ExteriorRate.zero h hs
    simp only [F,Pi.sub_apply,if_neg he,sub_zero]
    apply (ExteriorRate.nonzero h hs he).trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith [magnitude_pos]) (by positivity)) (decay_pos _).le
  intro k y
  have hc (j : ℤ) : ‖cutoff partition k j‖ ≤ bandConstant := by
    by_cases he : cutoff partition k j = 0
    · rw [he,norm_zero]; exact bandConstant_pos.le
    exact (partition_bands.smooth k).value
      (partition_bands.support k (subset_tsupport _ (Function.mem_support.mpr he)))
  change ‖∑ j ∈ index k, cutoff partition k j * F j * wave j y‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ index k, bandConstant * (C * decay j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul,wave_norm,mul_one,norm_mul]
      exact mul_le_mul (hc j) (hf j) (norm_nonneg _) bandConstant_pos.le
    _ ≤ bandConstant * (C * (∑' j : ℤ, decay j)) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (decay_summable.sum_le_tsum _ (fun j _ => (decay_pos j).le)) hC) bandConstant_pos.le
    _ = _ := by unfold C exteriorConstant; ring

#print axioms ExteriorRate.zero
#print axioms outside_bands
end SectionSeven
