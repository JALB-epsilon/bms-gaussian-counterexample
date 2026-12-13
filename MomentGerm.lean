import AtomicSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Recovering the finite moments from the central expansion

The k-th forward difference of the characteristic function is the integral
of (exp(itx) − 1)^k. Dividing by t^k gives the k-th moment as t tends
to zero. The bound |exp(itx) − 1| ≤ |tx| gives an integrable majorant.
This proves moment equality without differentiating a big-O remainder.
-/

noncomputable section
namespace AbsoluteMoment.Atomic

open MeasureTheory ProbabilityTheory Filter Asymptotics Complex
open scoped Topology

def osc (t x : ℝ) := Complex.exp ((t : ℂ) * x * I)

theorem osc_sub_bound (t x : ℝ) : ‖osc t x - 1‖ ≤ |t| * |x| := by
  convert Real.norm_exp_I_mul_ofReal_sub_one_le (x := t*x) using 1
  · unfold osc
    rw [ofReal_mul, mul_comm I]
  · rw [Real.norm_eq_abs, abs_mul]

theorem osc_slope (x : ℝ) : Tendsto (fun t : ℝ => (osc t x - 1) / (t : ℂ))
    (𝓝[≠] 0) (𝓝 (x * I)) := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using ofRealCLM.hasDerivAt (x := (0 : ℝ))
  simp_rw [div_eq_inv_mul, ← ofReal_inv]
  simpa only [zero_add, ofReal_zero, zero_mul, Complex.exp_zero, one_mul, osc, Complex.real_smul] using
    (((h.mul_const (x : ℂ)).mul_const I).cexp).tendsto_slope_zero

def diffIntegral (μ : Measure ℝ) (k : ℕ) (t : ℝ) :=
  ∫ x : ℝ, ((osc t x - 1) / (t : ℂ))^k ∂μ

theorem diffIntegral_tendsto {μ : Measure ℝ} {k : ℕ}
    (hi : Integrable (fun t : ℝ => t^k) μ) :
    Tendsto (diffIntegral μ k) (𝓝[≠] 0)
      (𝓝 (((∫ x : ℝ, x^k ∂μ) : ℂ) * I^k)) := by
  have hlim : (((∫ x : ℝ, x^k ∂μ) : ℂ) * I^k) = ∫ x : ℝ, (x * I)^k ∂μ := by
    simp_rw [mul_pow]
    erw [integral_mul_const (I^k) (fun x : ℝ => (x : ℂ)^k)]
    simp_rw [← Complex.ofReal_pow]
    erw [integral_ofReal]
  rw [hlim]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => |x|^k)
  · exact Eventually.of_forall fun t => by unfold osc; fun_prop
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < |t| := abs_pos.mpr ht
    apply Eventually.of_forall
    intro x
    rw [norm_pow, norm_div, norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ ht').mpr (by rw [mul_comm]; exact osc_sub_bound _ _)) _
  · simpa [Real.norm_eq_abs] using hi.norm
  · exact Eventually.of_forall fun x => (osc_slope x).pow k

theorem osc_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (osc t) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by unfold osc; fun_prop) ?_
  apply Eventually.of_forall
  intro x
  rw [osc, ← ofReal_mul, norm_exp_ofReal_mul_I]

theorem diffIntegral_expand {μ : Measure ℝ} [IsFiniteMeasure μ] (k : ℕ) (t : ℝ) :
    diffIntegral μ k t =
      (∑ i ∈ Finset.range (k+1),
        charFun μ (i*t) * (-1 : ℂ)^(k-i) * (k.choose i : ℂ)) / (t : ℂ)^k := by
  have he (i : ℕ) (x : ℝ) : osc t x^i = osc (i*t) x := by
    unfold osc
    rw [← exp_nat_mul, ofReal_mul, ofReal_natCast, mul_assoc, mul_assoc, mul_assoc]
  unfold diffIntegral
  simp_rw [div_pow, sub_eq_add_neg, add_pow, he]
  erw [integral_div (L:=ℂ), integral_finset_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    erw [integral_mul_const (L:=ℂ), integral_mul_const (L:=ℂ), charFun_apply_real]
    rfl
  · intro i _
    exact ((osc_integrable _).mul_const _).mul_const _

theorem scaled_germ {α k : ℕ} {d : ℝ → ℂ}
    (hd : d =O[𝓝 0] (fun t : ℝ => |t|^α)) (hk : k < α) (c : ℝ) :
    Tendsto (fun t : ℝ => d (c*t) / (t : ℂ)^k) (𝓝[≠] 0) (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => c*t) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_const_nhds (x := c) |>.mul (tendsto_id (x := 𝓝 (0 : ℝ)))
  have ho : (fun t : ℝ => |c*t|^α) =o[𝓝 0] (fun t : ℝ => (t : ℂ)^k) := by
    apply IsLittleO.of_norm_right
    simpa [Real.norm_eq_abs, abs_mul, mul_pow] using
      (isLittleO_pow_pow (𝕜 := ℝ) hk).norm_left.norm_right.const_mul_left (|c|^α)
  have hl := (hd.comp_tendsto h0).trans_isLittleO ho
  exact hl.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds

/-- Equality of the moments follows from a bound of strictly higher
order on the difference of the two characteristic functions. -/
theorem moment_eq_of_charFun {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {α k : ℕ} (hk : k < α)
    (hi : Integrable (fun t : ℝ => t^k) μ)
    (hj : Integrable (fun t : ℝ => t^k) ν)
    (hd : (fun t => charFun μ t - charFun ν t) =O[𝓝 0] (fun t : ℝ => |t|^α)) :
    (∫ x : ℝ, x^k ∂μ) = ∫ x : ℝ, x^k ∂ν := by
  let F := fun (i : ℕ) (t : ℝ) => (charFun μ (i*t) - charFun ν (i*t)) / (t : ℂ)^k *
    ((-1 : ℂ)^(k-i) * (k.choose i : ℂ))
  have h0 (i : ℕ) : Tendsto (F i) (𝓝[≠] 0) (𝓝 0) := by
    simpa [F] using (scaled_germ hd hk i).mul_const ((-1 : ℂ)^(k-i) * (k.choose i : ℂ))
  have hl : Tendsto (fun t => diffIntegral μ k t - diffIntegral ν k t) (𝓝[≠] 0) (𝓝 0) := by
    have hh := tendsto_finset_sum (f := F) (a := fun _ => 0)
      (Finset.range (k+1)) (fun i _ => h0 i)
    simp only [Finset.sum_const_zero] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [diffIntegral_expand, diffIntegral_expand, ← sub_div, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold F
    ring
  have hh := tendsto_nhds_unique ((diffIntegral_tendsto hi).sub (diffIntegral_tendsto hj)) hl
  simp_rw [← Complex.ofReal_pow] at hh
  erw [integral_ofReal (𝕜:=ℂ) (μ:=μ) (f:=fun x:ℝ=>x^k),
    integral_ofReal (𝕜:=ℂ) (μ:=ν) (f:=fun x:ℝ=>x^k)] at hh
  apply Complex.ofReal_injective
  exact mul_right_cancel₀ (pow_ne_zero k I_ne_zero) (sub_eq_zero.mp hh)

theorem gaussian_integrable_pow (k : ℕ) :
    Integrable (fun t : ℝ => t^k) (gaussianReal 0 1) := by
  rcases eq_or_ne k 0 with hk|hk
  · simp [hk]
  rw [← integrable_norm_iff (by fun_prop)]
  simpa [Real.norm_eq_abs] using (memLp_id_gaussianReal' (μ:=0) (v:=1) k
    (by simp)).integrable_norm_pow hk

theorem moment_eq_gaussian {μ : Measure ℝ} [IsFiniteMeasure μ] {Φ : ℝ → ℝ}
    {α k : ℕ} (hk : k < α) (hi : Integrable (fun t : ℝ => t^k) μ)
    (hφ : ∀ᶠ t in 𝓝 0, charFun μ t = (Φ t : ℂ))
    (ht : (fun t => Φ t - Real.exp (-t^2/2)) =O[𝓝 0] (fun t : ℝ => |t|^α)) :
    (∫ x : ℝ, x^k ∂μ) = ∫ x : ℝ, x^k ∂gaussianReal 0 1 := by
  apply moment_eq_of_charFun hk hi (gaussian_integrable_pow _)
  apply IsBigO.of_norm_left
  apply ht.norm_left.congr' _ (Eventually.of_forall fun _ => rfl)
  filter_upwards [hφ] with t h
  rw [h, charFun_gaussianReal]
  have he : (Real.exp (-t^2/2) : ℂ) =
      Complex.exp ((t : ℂ) * (↑(0:ℝ) : ℂ) * I - ((1 : NNReal) : ℂ) * (t : ℂ)^2 / 2) := by
    rw [ofReal_exp]
    congr 1
    simp [neg_div]
  rw [← he, ← ofReal_sub, norm_real]

end AbsoluteMoment.Atomic

