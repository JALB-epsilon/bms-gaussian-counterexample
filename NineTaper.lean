import NineSymbol
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A compact smooth taper

The taper equals one through radius one and vanishes from radius four
thirds. A lower radius bound handles the band K = 1. On higher bands the
support condition alone bounds the relative frequency scale.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section

def taper (x : ℝ) := 1 - Real.smoothTransition ((9/7) * (x^2-1))
def stretch (r x : ℝ) := taper (r⁻¹*x)
def taperC (x : ℝ) := (taper x:ℂ)
def stretchC (r x : ℝ) := (stretch r x:ℂ)

theorem taper_smooth : ContDiff ℝ 4 taper :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (f:=fun x:ℝ => 9/7*(x^2-1)) (by fun_prop))

theorem taperC_smooth : ContDiff ℝ 4 taperC :=
  Complex.ofRealCLM.contDiff.comp taper_smooth

theorem taper_even (x : ℝ) : taper (-x) = taper x := by simp [taper]

theorem taper_mono {x y : ℝ} (h : |x| ≤ |y|) : taper y ≤ taper x := by
  unfold taper
  apply sub_le_sub_left
  exact Real.smoothTransition.monotone (by nlinarith [sq_le_sq.mpr h])

theorem taper_range (x : ℝ) : taper x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
   sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem taper_one {x : ℝ} (hx : |x| ≤ 1) : taper x = 1 := by
  have h : x^2 ≤ 1^2 := sq_le_sq.mpr (by simpa using hx)
  rw [taper,Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]

theorem taper_zero {x : ℝ} (hx : 4/3 ≤ |x|) : taper x = 0 := by
  have h : (4/3:ℝ)^2 ≤ x^2 := sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0:ℝ)<4/3)])
  rw [taper,Real.smoothTransition.one_of_one_le (by linarith),sub_self]

theorem stretch_even (r x : ℝ) : stretch r (-x) = stretch r x := by
  rw [stretch,mul_neg,taper_even,stretch]

theorem stretch_smooth (r : ℝ) : ContDiff ℝ 4 (stretch r) :=
  taper_smooth.comp (f:=fun x => r⁻¹*x) (by fun_prop)

theorem stretchC_smooth (r : ℝ) : ContDiff ℝ 4 (stretchC r) :=
  Complex.ofRealCLM.contDiff.comp (stretch_smooth r)

variable {r x : ℝ}

theorem stretch_one (hr : 0 < r) (hx : |x| ≤ r) : stretch r x = 1 :=
  taper_one (by rw [abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,div_le_iff₀ hr,one_mul]
                exact hx)

theorem stretch_zero (hr : 0 < r) (hx : (4/3)*r ≤ |x|) : stretch r x = 0 :=
  taper_zero (by rw [abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,le_div_iff₀ hr]
                 exact hx)

theorem stretch_mono {t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (x : ℝ) :
    stretch r x ≤ stretch t x := by
  have ht := hr.trans_le hrt
  apply taper_mono
  rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),abs_of_pos (inv_pos.mpr ht)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hr hrt) (abs_nonneg _)

theorem stretch_compact (hr : 0 < r) : HasCompactSupport (stretch r) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=-2*r) (b:=2*r))
  intro x hx
  apply stretch_zero hr
  have h : ¬ |x| ≤ 2*r := by
    rw [abs_le]
    simpa [neg_mul,mem_Icc] using hx
  linarith

theorem taper_bound_exists :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ Icc (-2:ℝ) 2, ∀ i : ℕ, i ≤ 4 →
      ‖iteratedDeriv i taperC x‖ ≤ D := by
  let G (x : ℝ) := ∑ i ∈ Finset.range 5, ‖iteratedDeriv i taperC x‖
  have hg : Continuous G := by
    apply continuous_finset_sum
    intro i hi
    exact (taperC_smooth.continuous_iteratedDeriv i
      (small_order (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).norm
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (-2:ℝ) 2) hg.continuousOn
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro x hx i hi
  have he : ‖iteratedDeriv i taperC x‖ ≤ G x :=
    Finset.single_le_sum (f:=fun j => ‖iteratedDeriv j taperC x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  exact he.trans ((le_abs_self _).trans ((hD x hx).trans (le_max_right _ _)))

def taperConstant := 256^4 * Classical.choose taper_bound_exists
def bandConstant := taperConstant + taperConstant

theorem taperConstant_one : 1 ≤ taperConstant := by
  apply one_le_mul_of_one_le_of_one_le (by norm_num)
  exact (Classical.choose_spec taper_bound_exists).1

theorem bandConstant_one : 1 ≤ bandConstant := by
  unfold bandConstant
  linarith [taperConstant_one]

theorem bandConstant_pos : 0 < bandConstant := zero_lt_one.trans_le bandConstant_one

theorem stretch_symbol (hr : 1/256 ≤ r) (k : ℕ) : Symbol k taperConstant (stretchC r) := by
  have hp : 0 < r := by linarith
  refine ⟨stretchC_smooth _,?_⟩
  intro x hx i hi
  by_cases hz : |x| ≤ 2*r
  · have h : dyad k ≤ 256*r := by
      rcases hx.2 with he|he
      · rw [he,dyad,pow_zero]
        linarith
      · linarith
    have ha : |r⁻¹*x| ≤ 2 := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div,div_le_iff₀ hp]
      exact hz
    have hb := (Classical.choose_spec taper_bound_exists).2 _ (abs_le.mp ha) i hi
    change dyad k^i * ‖iteratedDeriv i (fun t => taperC (r⁻¹*t)) x‖ ≤ _
    erw [iteratedDeriv_comp_const_smul (taperC_smooth.of_le (small_order hi)) r⁻¹]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (inv_pos.mpr hp) _),
      ←mul_assoc,←mul_pow]
    have hk := dyad_pos k
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) ((mul_inv_le_iff₀ hp).mpr h) i).trans
      (pow_le_pow_right₀ (by norm_num) hi)) hb (norm_nonneg _) (by norm_num)
  · have he : stretchC r =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
      filter_upwards [continuous_abs.continuousAt.eventually
        (lt_mem_nhds (not_le.mp hz))] with y hy
      change 2*r < |y| at hy
      rw [stretchC,stretch_zero hp (by linarith),Complex.ofReal_zero]
    exact (ScaledAt.vanish k he i hi).trans (zero_le_one.trans taperConstant_one)

#print axioms stretch_symbol

end
end SectionNine

