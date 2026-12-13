import Theorem1

/-!
# Strictness and returns of the characteristic function

The grid of positive atoms is dense. This forces strict modulus below
one at each nonzero frequency. The same grid supplies an explicit
sequence of frequencies tending to infinity on which the characteristic
function converges to one. Both conclusions use the same law.
-/

noncomputable section
namespace AbsoluteMoment.Atomic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology ComplexConjugate

variable {μ : ProbabilityMeasure ℝ} {σ : ℝ} {j : ℕ}

/-- Every real number lies within one grid spacing of a rescaled
integer with a power of five in the denominator. -/
theorem dense_five_grid (hσ : 0 < σ) : Dense {x : ℝ | σ*x ∈ baseFive} := by
  apply Metric.dense_iff.mpr
  intro x r hr
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(σ*r)) (by norm_num : (1:ℝ)<5)
  let a := (5:ℝ)^n*σ
  have ha : 0 < a := by unfold a;positivity
  have hb : 1 < a*r := by
    rw [div_lt_iff₀ (by positivity)] at hn
    simpa only [a,mul_assoc] using hn
  let k := ⌊a*x⌋
  refine ⟨(k:ℝ)/a,?_,?_⟩
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have h1 : (k:ℝ) ≤ a*x := Int.floor_le _
    have h2 : a*x < k+1 := Int.lt_floor_add_one _
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ ha]
      linarith
    · rw [sub_lt_iff_lt_add,div_lt_iff₀ ha]
      linarith
  · refine ⟨n,k,?_⟩
    rw [←mul_assoc]
    exact mul_div_cancel₀ _ ha.ne'

namespace PaperLaw

theorem ae_grid (h : PaperLaw j σ μ) (hσ : 1 < σ) :
    ∀ᵐ x ∂(μ : Measure ℝ), σ*x ∈ baseFive := by
  have hs : σ ≠ 0 := by linarith
  exact (mem_ae_iff_prob_eq_one
    (countable_baseFive.preimage (mul_right_injective₀ hs)).measurableSet).mpr h.concentrated

theorem positive_iff (h : PaperLaw j σ μ) (hσ : 1 < σ) (x : ℝ) :
    0 < (μ : Measure ℝ) {x} ↔ σ*x ∈ baseFive := by
  have hs : σ ≠ 0 := by linarith
  constructor
  · intro hx
    by_contra he
    exact hx.not_ge ((measure_mono (singleton_subset_iff.mpr he)).trans_eq
      (ae_iff.mp (h.ae_grid hσ)))
  · intro hx
    exact (h.atoms _ hx).trans_le (measure_mono (by
      intro y hy
      exact mem_singleton_iff.mpr (mul_left_cancel₀ hs hy)))

theorem dense_atoms (h : PaperLaw j σ μ) (hσ : 1 < σ) :
    Dense {x : ℝ | 0 < (μ : Measure ℝ) {x}} :=
  (dense_five_grid (zero_lt_one.trans hσ)).mono (fun x hx => (h.positive_iff hσ x).mpr hx)

/-- The explicit sequence is 2πσ5ⁿ. It violates every eventual
strict upper bound on the modulus at positive frequencies. -/
theorem returns (h : PaperLaw j σ μ) (hσ : 1 < σ) : Returns μ σ where
  diverges := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 5)).const_mul_atTop
    (mul_pos (by positivity) (zero_lt_one.trans hσ))
  limit := group_returns μ σ (h.ae_grid hσ)
  unbounded_frequencies _ hc := no_cramer μ (zero_lt_one.trans hσ) (h.ae_grid hσ) hc

theorem continuous_zero_of_ae (h : PaperLaw j σ μ) (hσ : 1 < σ) {f : ℝ → ℝ}
    (hc : Continuous f) (hf : f =ᵐ[(μ : Measure ℝ)] 0) (x : ℝ) : f x = 0 := by
  have he : {y : ℝ | 0 < (μ : Measure ℝ) {y}} ⊆ {y : ℝ | f y = 0} := by
    intro y hy
    by_contra hn
    exact (show 0 < (μ : Measure ℝ) {y} from hy).not_ge
      ((measure_mono (singleton_subset_iff.mpr hn)).trans_eq (ae_iff.mp hf))
  exact closure_minimal he (isClosed_eq hc continuous_const) (h.dense_atoms hσ x)

/-- Strictness at every individual nonzero frequency. -/
theorem strict_charFun (h : PaperLaw j σ μ) (hσ : 1 < σ) {t : ℝ} (ht : t ≠ 0) :
    ‖charFun (μ : Measure ℝ) t‖ < 1 := by
  apply (norm_charFun_le_one _).lt_of_ne
  intro he
  let a := charFun (μ : Measure ℝ) t
  let f (x : ℝ) := conj a * Complex.exp ((t:ℂ)*x*Complex.I)
  have hu (x : ℝ) : ‖f x‖ = 1 := by
    unfold f a
    rw [norm_mul,Complex.norm_conj,he,←Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul]
  have hc : Continuous f := by unfold f;fun_prop
  have hi : Integrable f (μ : Measure ℝ) :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun x => (hu x).le)
  have hm : (∫ x, f x ∂(μ : Measure ℝ)) = 1 := by
    unfold f
    erw [integral_const_mul,←charFun_apply_real]
    change conj a * a = 1
    rw [Complex.conj_mul',show ‖a‖ = 1 from he]
    simp
  let g (x : ℝ) := 1 - (f x).re
  have hg : Integrable g (μ : Measure ℝ) := (integrable_const 1).sub hi.re
  have hn : 0 ≤ g := fun x => sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hu x))
  have h0 : (∫ x, g x ∂(μ : Measure ℝ)) = 0 := by
    unfold g
    erw [integral_sub (integrable_const 1) hi.re,integral_re hi,hm]
    simp
  have hg' := h.continuous_zero_of_ae hσ (f:=g)
    (continuous_const.sub (Complex.continuous_re.comp hc)) ((integral_eq_zero_iff_of_nonneg hn hg).mp h0)
  have h1 := hg' 0
  have h2 := hg' (π/t)
  have hπ : (t:ℂ)*↑(π/t) = (π:ℂ) := by
    rw [←Complex.ofReal_mul,mul_div_cancel₀ _ ht]
  simp [g,f] at h1
  simp only [g,f,hπ,Complex.exp_pi_mul_I,mul_neg,mul_one,Complex.neg_re,Complex.conj_re] at h2
  linarith

/-- The modulus tends to one along the return frequencies of this law.
The pullback by absolute value takes the limsup as |t| tends to infinity. -/
theorem limsup_charFun
    (h : PaperLaw j σ μ) (hσ : 1 < σ) :
    limsup (fun t : ℝ => ‖charFun (μ : Measure ℝ) t‖) (comap (fun t : ℝ => |t|) atTop) = 1 := by
  let l := comap (fun t : ℝ => |t|) atTop
  let r := fun g : ℕ => 2 * π * σ * 5^g
  have hr : Tendsto r atTop l :=
    tendsto_comap_iff.mpr (tendsto_abs_atTop_atTop.comp (h.returns hσ).diverges)
  haveI : l.NeBot := hr.neBot
  have hb : ∀ᶠ t in l, ‖charFun (μ : Measure ℝ) t‖ ≤ 1 :=
    Eventually.of_forall fun _ => norm_charFun_le_one _
  apply le_antisymm
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le l fun _ => norm_nonneg _) hb
  · refine le_limsup_of_le ⟨1, hb⟩ (fun b hbound => ?_)
    have hlim : Tendsto (fun g => ‖charFun (μ : Measure ℝ) (r g)‖) atTop (𝓝 1) := by
      simpa only [norm_one] using (h.returns hσ).limit.norm
    exact le_of_tendsto hlim (hr.eventually hbound)

end PaperLaw

/-- Frequency corollary to Theorem 1. The law realizing all the
identities has strict inequality at every nonzero frequency and returns
arbitrarily close to one along the displayed powers of five. -/
theorem Theorem1.frequency_corollary (h : Theorem1) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∃ σ : ℝ, 1 < σ ∧ ∃ μ : ProbabilityMeasure ℝ, PaperLaw j σ μ ∧
        Dense {x : ℝ | 0 < (μ : Measure ℝ) {x}} ∧
        (∀ t : ℝ, t ≠ 0 → ‖charFun (μ : Measure ℝ) t‖ < 1) ∧
        Tendsto (fun n : ℕ => 2 * π * σ * 5^n) atTop atTop ∧
        Tendsto (fun n : ℕ => charFun (μ : Measure ℝ) (2 * π * σ * 5^n)) atTop (𝓝 1) := by
  obtain ⟨j₀,hj₀⟩ := h
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨σ,hσ,μ,hμ⟩ := hj₀ j hj
  exact ⟨σ,hσ,μ,hμ,hμ.dense_atoms hσ,fun _ => hμ.strict_charFun hσ,
    (hμ.returns hσ).diverges,(hμ.returns hσ).limit⟩

end AbsoluteMoment.Atomic
end
