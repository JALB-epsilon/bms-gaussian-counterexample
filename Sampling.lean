import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Sampling on the real line

The scale is a positive integer `n`.  The samples of the inverse Fourier
transform lie at `g - r/n`, for `(g,r) : ℤ × Fin n`.  We obtain the identity
from Poisson summation on the unit circle by dilating the input by `n`.
For the grid estimate, four differentiated symbol bounds yield the translated
kernel estimate. A telescoping bound on both halves of the lattice completes
the estimate uniformly in frequency scale and in the observation point.
-/

open MeasureTheory Filter Asymptotics
open scoped FourierTransform

noncomputable section

namespace MellinSampling

/-- Inverse Fourier integral with the positive phase. -/
def inverse (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ t : ℝ, f t * Complex.exp (↑(2 * Real.pi * y * t) * Complex.I)

/-- These samples are integrals of absolutely integrable functions. -/
theorem integrable_inverse_kernel {f : ℝ → ℂ} (hc : Continuous f)
    (hk : HasCompactSupport f) (y : ℝ) :
    Integrable fun t => f t * Complex.exp (↑(2 * Real.pi * y * t) * Complex.I) := by
  let e (t : ℝ) := Complex.exp (↑(2 * Real.pi * y * t) * Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  exact (hc.mul he).integrable_of_hasCompactSupport (hk.mul_right (f' := e))

/-- The sample locations in the original coordinates. -/
def grid {n : ℕ} (p : ℤ × Fin n) : ℝ := (p.1 : ℝ) - (p.2.val : ℝ) / n

/-- Negating both the quotient and the final integer in Euclidean division
gives the desired bijection with a minus sign on the remainder. -/
def gridIndex (n : ℕ) [NeZero n] : ℤ × Fin n ≃ ℤ :=
  ((Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl (Fin n))).trans
    (Int.divModEquiv n).symm).trans (Equiv.neg ℤ)

theorem gridIndex_apply {n : ℕ} [NeZero n] (p : ℤ × Fin n) :
    gridIndex n p = (n : ℤ) * p.1 - p.2.val := by
  change -((Int.divModEquiv n).symm (-p.1, p.2)) = _
  rw [Int.divModEquiv_symm_apply]
  dsimp
  ring

theorem grid_eq {n : ℕ} [NeZero n] (p : ℤ × Fin n) :
    grid p = (gridIndex n p : ℝ) / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [grid, gridIndex_apply]
  push_cast
  field_simp

/-- The scaled Fourier coefficient, including the Jacobian. -/
theorem fourier_scaled (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (fun x : ℝ => f (a * x)) w = (a : ℂ)⁻¹ * inverse f (-w / a) := by
  let F (t : ℝ) := f t * Complex.exp (↑(2 * Real.pi * (-w / a) * t) * Complex.I)
  calc
    _ = ∫ x, F (a * x) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [F]
      rw [smul_eq_mul, mul_comm (Complex.exp _)]
      have he : 2 * Real.pi * (-w / a) * (a * x) = -2 * Real.pi * x * w := by
        field_simp
      rw [he]
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha)]
      exact (Complex.real_smul (x := a⁻¹) (z := ∫ y, F y)).trans (by rw [Complex.ofReal_inv]; rfl)

private theorem compact_decay {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hf
  exact (isBigO_zero _ _).congr' hf.symm EventuallyEq.rfl

/-- The phase in the synthesis sum. -/
def phase (y ξ : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * y * ξ) * Complex.I)

theorem norm_phase (y ξ : ℝ) : ‖phase y ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def poissonIndex (n : ℕ) [NeZero n] : ℤ × Fin n ≃ ℤ :=
  (gridIndex n).trans (Equiv.neg ℤ)

private theorem coefficient {n : ℕ} [NeZero n] (f : ℝ → ℂ) (p : ℤ × Fin n) :
    𝓕 (fun x : ℝ => f (n * x)) (poissonIndex n p : ℝ) =
      (n : ℂ)⁻¹ * inverse f (grid p) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [fourier_scaled f hn, grid_eq]
  change (↑(n : ℝ) : ℂ)⁻¹ * inverse f (-((-(gridIndex n p) : ℤ) : ℝ) / n) = _
  rw [Int.cast_neg, neg_neg, Complex.ofReal_natCast]

private theorem basis {n : ℕ} [NeZero n] (p : ℤ × Fin n) (ξ : ℝ) :
    fourier (poissonIndex n p) ((ξ / n : ℝ) : UnitAddCircle) = phase (grid p) ξ := by
  rw [fourier_coe_apply, phase, grid_eq]
  congr 1
  change 2 * ↑Real.pi * Complex.I * ↑(-(gridIndex n p)) * ↑(ξ / n) / ↑(1 : ℝ) = _
  push_cast
  ring

/-- Sampling identity for a continuous compactly supported input with
summable inverse Fourier samples. -/
theorem sampling {n : ℕ} [NeZero n] {f : ℝ → ℂ}
    (hc : Continuous f) (hk : HasCompactSupport f)
    (hs : Summable fun p : ℤ × Fin n => inverse f (grid p)) (ξ : ℝ) :
    (n : ℂ)⁻¹ * (∑' p : ℤ × Fin n, phase (grid p) ξ * inverse f (grid p)) =
      ∑' j : ℤ, f (ξ + j * n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let F : ℝ → ℂ := fun x => f (n * x)
  have hFc : Continuous F := hc.comp (continuous_const.mul continuous_id)
  have hFk : HasCompactSupport F := by
    simpa only [smul_eq_mul] using hk.comp_smul (c := (n : ℝ)) hn
  have hFs : Summable (fun k : ℤ => 𝓕 F k) := by
    apply (poissonIndex n).summable_iff.mp
    exact (hs.mul_left (n : ℂ)⁻¹).congr fun p => (coefficient f p).symm
  have he := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    hFc one_lt_two (compact_decay hFk) hFs (ξ / n)
  calc
    _ = ∑' p : ℤ × Fin n,
        𝓕 F (poissonIndex n p) * fourier (poissonIndex n p) ((ξ / n : ℝ) : UnitAddCircle) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro p
      unfold F
      rw [coefficient, basis]
      ring
    _ = ∑' k : ℤ, 𝓕 F k * fourier k ((ξ / n : ℝ) : UnitAddCircle) :=
      (poissonIndex n).tsum_eq (fun k => 𝓕 F k * fourier k ((ξ / n : ℝ) : UnitAddCircle))
    _ = _ := by
      rw [← he]
      apply tsum_congr
      intro j
      unfold F
      congr 1
      field_simp

/-- Finite support of the periodization at any fixed frequency. -/
theorem finite_shifts {n : ℕ} [NeZero n] {f : ℝ → ℂ}
    (hk : HasCompactSupport f) (ξ : ℝ) :
    (Function.support fun j : ℤ => f (ξ + j * n)).Finite := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hd : HasCompactSupport (fun t : ℝ => f (ξ + t * n)) :=
    (hk.comp_homeomorph (Homeomorph.addLeft ξ)).comp_homeomorph
      (Homeomorph.mulRight₀ (n : ℝ) hn)
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hd
  exact hd.comp_tendsto Int.tendsto_coe_cofinite

/-- Multiplication by the negative phase preserves absolute convergence. -/
theorem summable_synthesis {n : ℕ} {f : ℝ → ℂ}
    (hs : Summable fun p : ℤ × Fin n => inverse f (grid p)) (ξ : ℝ) :
    Summable fun p : ℤ × Fin n => ‖phase (grid p) ξ * inverse f (grid p)‖ := by
  simp only [norm_mul, norm_phase, one_mul]
  exact @Summable.norm _ _ _ _ Complex.instFiniteDimensionalReal _ hs

private theorem summable_weight :
    Summable fun g : ℤ => 1 / (1 + |(g : ℝ)|) ^ 2 := by
  have h := (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)
  apply Summable.of_nat_of_neg
  · simpa [add_comm] using h
  · simpa [add_comm] using h

/-- A summable majorant over all grid points of one level. -/
theorem summable_grid_majorant (n : ℕ) (C : ℝ) :
    Summable fun p : ℤ × Fin n => C / (1 + |(p.1 : ℝ)|) ^ 2 := by
  have ht := summable_weight.mul_of_nonneg (hasSum_fintype (fun _ : Fin n => (1 : ℝ))).summable
    (fun _ => by dsimp; positivity) (fun _ => zero_le_one)
  simpa only [mul_one, mul_one_div] using ht.mul_left C

/-- The displacement estimate at one fixed level suffices for summability. -/
theorem summable_of_sample_bound {n : ℕ} {f : ℝ → ℂ} {C : ℝ}
    (hb : ∀ p : ℤ × Fin n, ‖inverse f (grid p)‖ ≤ C / (1 + |(p.1 : ℝ)|) ^ 2) :
    Summable fun p : ℤ × Fin n => inverse f (grid p) := by
  exact (summable_grid_majorant n C).of_norm_bounded hb

/-- Formula with the pointwise complex multiplier and explicit iterated grid sum. -/
theorem sampling_of_bound {n : ℕ} [NeZero n] {f : ℝ → ℂ} {C : ℝ}
    (hc : Continuous f) (hk : HasCompactSupport f)
    (hb : ∀ p : ℤ × Fin n, ‖inverse f (grid p)‖ ≤ C / (1 + |(p.1 : ℝ)|) ^ 2)
    (P : ℂ) (ξ : ℝ) :
    P * (n : ℂ)⁻¹ * (∑' g : ℤ, ∑ r : Fin n,
      phase (g - (r.val : ℝ) / n) ξ * inverse f (g - (r.val : ℝ) / n)) =
      P * ∑' j : ℤ, f (ξ + j * n) := by
  have hs := summable_of_sample_bound hb
  have h := sampling hc hk hs ξ
  have hsum := (summable_synthesis hs ξ).of_norm
  rw [hsum.tsum_prod] at h
  simp_rw [tsum_fintype] at h
  rw [mul_assoc, ← h]
  rfl

/-- The identity as an equality of functions on the whole real line.
The weight can be arbitrary and a constant complex scalar can multiply the samples. -/
theorem weighted_sampling {n : ℕ} [NeZero n] {f : ℝ → ℂ}
    (hc : Continuous f) (hk : HasCompactSupport f)
    (hs : Summable fun p : ℤ × Fin n => inverse f (grid p)) (W : ℝ → ℂ) (c : ℂ) :
    (fun ξ => W ξ * (n : ℂ)⁻¹ * (∑' p : ℤ × Fin n,
      phase (grid p) ξ * (c * inverse f (grid p)))) =
    (fun ξ => W ξ * ∑' j : ℤ, c * f (ξ + j * n)) := by
  funext ξ
  have he (p : ℤ × Fin n) : phase (grid p) ξ * (c * inverse f (grid p)) =
      c * (phase (grid p) ξ * inverse f (grid p)) := mul_left_comm _ _ _
  simp_rw [he, tsum_mul_left (a := c)]
  rw [← sampling hc hk hs ξ]
  ring

/-- Continuity follows from the uniform convergence of the sampling expansion. -/
theorem continuous_periodization {n : ℕ} [NeZero n] {f : ℝ → ℂ}
    (hc : Continuous f) (hk : HasCompactSupport f)
    (hs : Summable fun p : ℤ × Fin n => inverse f (grid p)) :
    Continuous fun ξ : ℝ => ∑' j : ℤ, f (ξ + j * n) := by
  simp_rw [← sampling hc hk hs]
  apply continuous_const.mul
  apply continuous_tsum (u := fun p => ‖inverse f (grid p)‖)
  · intro p
    unfold phase
    fun_prop
  · exact @Summable.norm _ _ _ _ Complex.instFiniteDimensionalReal _ hs
  · intro p ξ
    rw [norm_mul, norm_phase, one_mul]

/-- The support bound for the even extension of the level cutoff times the input. -/
def InBand (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, (n : ℝ) / 32 < |x| → f x = 0

theorem InBand.compact {n : ℕ} {f : ℝ → ℂ} (hf : InBand n f) : HasCompactSupport f := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -((n : ℝ) / 32)) (b := n / 32))
  intro x hx
  apply hf x
  exact lt_of_not_ge fun h => hx (abs_le.mp h)

/-- Every nonzero alias vanishes throughout the central region, including its boundary. -/
theorem alias_zero {n : ℕ} [NeZero n] {f : ℝ → ℂ} (hf : InBand n f)
    {ξ : ℝ} (hξ : |ξ| ≤ 3 * (n : ℝ) / 4) {j : ℤ} (hj : j ≠ 0) :
    f (ξ + j * n) = 0 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hj' : 1 ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have ha : (n : ℝ) ≤ |(j : ℝ) * n| := by
    rw [abs_mul, abs_of_pos hn]
    exact le_mul_of_one_le_left hn.le hj'
  have ht := abs_sub_abs_le_abs_sub ((j : ℝ) * n) (-ξ)
  rw [abs_neg, sub_neg_eq_add, add_comm _ ξ] at ht
  exact hf _ (by linarith)

/-- Isolate all terms of the periodization except the central copy. -/
def aliases (n : ℕ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∑' j : ℤ, if j = 0 then 0 else f (ξ + j * n)

/-- Nonzero shifts equal the entire sampled expression times any cutoff with
the two prescribed plateaus. No regularity of the cutoff is needed for the equality. -/
theorem aliases_eq_cutoff {n : ℕ} [NeZero n] {f : ℝ → ℂ}
    (hf : InBand n f) (χ : ℝ → ℂ)
    (h₀ : ∀ x, |x| ≤ (n : ℝ) / 2 → χ x = 0)
    (h₁ : ∀ x, 3 * (n : ℝ) / 4 ≤ |x| → χ x = 1) (ξ : ℝ) :
    aliases n f ξ = χ ξ * ∑' j : ℤ, f (ξ + j * n) := by
  have ht := (summable_of_finite_support (finite_shifts (n := n) hf.compact ξ)).tsum_eq_add_tsum_ite 0
  have hs : (∑' j : ℤ, f (ξ + j * n)) = f ξ + aliases n f ξ := by
    simpa only [Int.cast_zero, zero_mul, add_zero, aliases] using ht
  rw [hs]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  by_cases hξ : |ξ| ≤ 3 * (n : ℝ) / 4
  · have ha : aliases n f ξ = 0 := by
      unfold aliases
      rw [tsum_eq_single 0]
      · exact if_pos rfl
      · intro j hj
        rw [if_neg hj, alias_zero hf hξ hj]
    rw [ha, add_zero]
    by_cases hsmall : |ξ| ≤ (n : ℝ) / 2
    · rw [h₀ _ hsmall, zero_mul]
    · rw [hf ξ (by linarith), mul_zero]
  · rw [h₁ ξ (le_of_not_ge hξ), hf ξ (by linarith), zero_add, one_mul]

/-- The site displacement with signed phase parameter `a = τ a₀ vℓ`. -/
def displacement {n : ℕ} (f : ℝ → ℂ) (a : ℝ) (p : ℤ × Fin n) : ℂ :=
  Complex.exp (↑(-a) * Complex.I) * inverse f (grid p)

/-- A fixed level of the ideal derivative, before cancellation of the site phases. -/
def level (n : ℕ) (f : ℝ → ℂ) (a : ℝ) (P : ℂ) (ξ : ℝ) : ℂ :=
  (n : ℂ)⁻¹ * ∑' p : ℤ × Fin n, phase (grid p) ξ *
    (Complex.exp (↑a * Complex.I) * P) * displacement f a p

/-- The estimate on the actual displacements gives precisely the sampling
bound, for both signs of the site. -/
theorem norm_displacement {n : ℕ} (f : ℝ → ℂ) (a : ℝ) (p : ℤ × Fin n) :
    ‖displacement f a p‖ = ‖inverse f (grid p)‖ := by
  rw [displacement, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Sampling for the ideal derivative with the displacement estimate as input. -/
theorem level_sampling {n : ℕ} [NeZero n] {f : ℝ → ℂ} {a C : ℝ}
    (hc : Continuous f) (hk : HasCompactSupport f)
    (hb : ∀ p : ℤ × Fin n, ‖displacement f a p‖ ≤ C / (1 + |(p.1 : ℝ)|) ^ 2)
    (P : ℂ) (ξ : ℝ) :
    level n f a P ξ = P * ∑' j : ℤ, f (ξ + j * n) := by
  simp_rw [norm_displacement] at hb
  rw [← sampling hc hk (summable_of_sample_bound hb), level, mul_left_comm P (n : ℂ)⁻¹,
    ← tsum_mul_left (a := P)]
  congr 1
  apply tsum_congr
  intro p
  have he : Complex.exp (↑a * Complex.I) * Complex.exp (↑(-a) * Complex.I) = 1 := by
    rw [← Complex.exp_add, Complex.ofReal_neg, neg_mul, add_neg_cancel, Complex.exp_zero]
  unfold displacement
  calc
    _ = (Complex.exp (↑a * Complex.I) * Complex.exp (↑(-a) * Complex.I)) *
        (P * (phase (grid p) ξ * inverse f (grid p))) := by ring
    _ = _ := by rw [he, one_mul]

/-- Weighted nonzero shifts of a cutoff input, expressed by sampling the
original displacements followed by the outer cutoff. -/
theorem level_aliases {n : ℕ} [NeZero n] {θ : ℝ → ℝ} {u : ℝ → ℂ} {a C : ℝ}
    (hθ : Continuous θ) (hu : Continuous u)
    (hs : ∀ x, (n : ℝ) / 32 < |x| → θ x = 0)
    (hb : ∀ p : ℤ × Fin n, ‖displacement (fun t => θ t * u t) a p‖ ≤
      C / (1 + |(p.1 : ℝ)|) ^ 2)
    (χ : ℝ → ℂ) (h₀ : ∀ x, |x| ≤ (n : ℝ) / 2 → χ x = 0)
    (h₁ : ∀ x, 3 * (n : ℝ) / 4 ≤ |x| → χ x = 1) (P : ℂ) (ξ : ℝ) :
    P * aliases n (fun t => θ t * u t) ξ =
      χ ξ * level n (fun t => θ t * u t) a P ξ := by
  have hc : Continuous fun t => (θ t : ℂ) * u t := by fun_prop
  have hf : InBand n (fun t => θ t * u t) := by
    intro x hx
    simp [hs x hx]
  rw [level_sampling hc hf.compact hb, aliases_eq_cutoff hf χ h₀ h₁, mul_left_comm P]

/-! ## Uniform bounds for the lattice sum -/

/-- A one-sided decreasing majorant with a telescoping tail. -/
private theorem half_lattice {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ => s / (1 + s * k)^2) ∧
    (∑' k : ℕ, s / (1 + s * k)^2) ≤ 1 + s := by
  let A (k : ℕ) := 1 + s * k
  have hp (k : ℕ) : 0 < A k := by unfold A; positivity
  have hd (k : ℕ) : A (k + 1) = A k + s := by
    unfold A
    push_cast
    ring
  have ht (k : ℕ) : s / A (k+1)^2 ≤ 1 / A k - 1 / A (k+1) := by
    calc
      _ ≤ s / (A k * A (k+1)) := by
        apply div_le_div_of_nonneg_left hs.le (mul_pos (hp k) (hp _))
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by rw [hd]; linarith) (hp _).le
      _ = _ := by
        have hk := hp k
        have hk' := hp (k+1)
        field_simp
        linarith [hd k]
  have hb (m : ℕ) : (∑ k ∈ Finset.range m, s / A k ^ 2) ≤ 1 + s := by
    cases m with
    | zero => simp; positivity
    | succ m =>
      rw [Finset.sum_range_succ']
      have ht' := Finset.sum_le_sum (s := Finset.range m) (fun k _ => ht k)
      rw [Finset.sum_range_sub' (fun k => 1 / A k)] at ht'
      have h₀ : A 0 = 1 := by simp [A]
      rw [h₀, div_one] at ht'
      rw [h₀, one_pow, div_one]
      linarith [one_div_pos.mpr (hp m)]
  have hpos (k : ℕ) : 0 ≤ s / A k^2 := by positivity
  exact ⟨summable_of_sum_range_le hpos hb, Real.tsum_le_of_sum_range_le hpos hb⟩

/-- Sum over the two half-lattices separated by the floor of the observation point. -/
theorem lattice {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Summable (fun j : ℤ => s / (1 + s * |x - j|)^2) ∧
    (∑' j : ℤ, s / (1 + s * |x - j|)^2) ≤ 2 * (1 + s) := by
  let f (j : ℤ) := s / (1 + s * |x - j|)^2
  let e := Equiv.subLeft ⌊x⌋
  let g := f ∘ e
  obtain ⟨hsum, hb⟩ := half_lattice hs
  have h (a : ℕ → ℤ) (ha : ∀ k : ℕ, (k : ℝ) ≤ |x - e (a k)|) :
      Summable (fun k => g (a k)) ∧ (∑' k, g (a k)) ≤ 1 + s := by
    have hd (k : ℕ) : g (a k) ≤ s / (1 + s * k)^2 := by
      apply div_le_div_of_nonneg_left hs.le (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (add_le_add_right (mul_le_mul_of_nonneg_left (ha k) hs.le) _) _
    have hg := hsum.of_nonneg_of_le (fun k => by dsimp [g, f]; positivity) hd
    exact ⟨hg, (hg.tsum_le_tsum hd hsum).trans hb⟩
  have hleft := h (fun k => k) (by
    intro k
    refine le_trans ?_ (le_abs_self _)
    rw [Equiv.subLeft_apply]
    push_cast
    linarith [Int.floor_le x])
  have hright := h (fun k => -(k + 1)) (by
    intro k
    refine le_trans ?_ (neg_le_abs _)
    rw [Equiv.subLeft_apply]
    push_cast
    linarith [Int.lt_floor_add_one x])
  have H := HasSum.of_nat_of_neg_add_one (f := g) hleft.1.hasSum hright.1.hasSum
  have H' := (e.hasSum_iff (f := f)).mp H
  exact ⟨H'.summable, H'.tsum_eq.le.trans (by rw [two_mul]; exact add_le_add hleft.2 hright.2)⟩

/-- Normalized kernel after multiplication by the quadratic spatial weight. -/
def gridKernel {n : ℕ} (K y : ℝ) (p : ℤ × Fin n) : ℝ :=
  (K / n) / (1 + K * |y - grid p|)^2

/-- The lattice bound in the manuscript's grid coordinates. -/
theorem grid_kernel_bound {n : ℕ} [NeZero n] {K : ℝ} (hK : 0 < K) (y : ℝ) :
    Summable (gridKernel (n := n) K y) ∧
    (∑' p : ℤ × Fin n, gridKernel K y p) ≤ 2 * (1 + K / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let f (j : ℤ) := (K / n) / (1 + (K / n) * |n * y - j|)^2
  have he : gridKernel (n := n) K y = f ∘ gridIndex n := by
    funext p
    have h : (n : ℝ) * y - gridIndex n p = (n : ℝ) * (y - grid p) := by
      rw [grid_eq, mul_sub, mul_div_cancel₀ _ hn.ne']
    dsimp only [gridKernel, Function.comp, f]
    rw [h, abs_mul, abs_of_pos hn, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
  obtain ⟨hs, hb⟩ := lattice (div_pos hK hn) (n * y)
  rw [he]
  exact ⟨(gridIndex n).summable_iff.mpr hs, ((gridIndex n).tsum_eq f).le.trans hb⟩

private theorem spatial_weight {n : ℕ} [NeZero n] {K : ℝ} (hK : 1 ≤ K)
    (y : ℝ) (p : ℤ × Fin n) :
    (1 + |y|)^2 ≤ 4 * (1 + |(p.1 : ℝ)|)^2 * (1 + K * |y - grid p|)^2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hr : (p.2.val : ℝ) / n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast p.2.isLt.le)
  have hg : |grid p| ≤ |(p.1 : ℝ)| + 1 := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (show 0 ≤ (p.2.val : ℝ) / n by positivity)]
    exact add_le_add le_rfl hr
  have hy : |y| ≤ |y - grid p| + |grid p| := by
    simpa only [sub_add_cancel] using abs_add_le (y - grid p) (grid p)
  have hgap := le_mul_of_one_le_left (abs_nonneg (y - grid p)) hK
  have h : 1 + |y| ≤ 2 * (1 + |(p.1 : ℝ)|) * (1 + K * |y - grid p|) := by
    have hh : 0 ≤ |(p.1 : ℝ)| * (K * |y - grid p|) := by positivity
    linarith [abs_nonneg (p.1 : ℝ), abs_nonneg (y - grid p)]
  have hs := pow_le_pow_left₀ (by positivity) h 2
  simpa only [mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using hs

/-- A grid estimate for arbitrary complex data at the translated kernel points. -/
theorem weighted_grid_bound {n : ℕ} [NeZero n] {K D : ℝ} (hK : 1 ≤ K) (hD : 0 ≤ D)
    (y : ℝ) (F : ℤ × Fin n → ℂ)
    (hF : ∀ p, ‖F p‖ ≤ D / (1 + |(p.1 : ℝ)|)^2 * K / (1 + K * |y - grid p|)^4) :
    Summable F ∧
    (1 + |y|)^2 * ‖(n : ℂ)⁻¹ * (∑' p, F p)‖ ≤ 8 * D * (1 + K / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hK' : 0 < K := zero_lt_one.trans_le hK
  let A := 4 * D * n / (1 + |y|)^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hb (p : ℤ × Fin n) : ‖F p‖ ≤ A * gridKernel K y p := by
    apply (hF p).trans
    have hw := spatial_weight hK y p
    unfold A gridKernel
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hw hD]
  obtain ⟨hs, ht⟩ := grid_kernel_bound (n := n) hK' y
  have ha := (hs.mul_left A).of_norm_bounded hb
  have hu := tsum_of_norm_bounded (hs.hasSum.mul_left A) hb
  refine ⟨ha, ?_⟩
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (1 + |y|)^2 * ((n : ℝ)⁻¹ * (A * (2 * (1 + K / n)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left ht hA))
          (inv_nonneg.mpr hn.le)) (sq_nonneg _)
    _ = _ := by unfold A; field_simp; ring

/-! ## Decay of the inverse Fourier kernel -/

private theorem inverse_le (f : ℝ → ℂ) (y : ℝ) :
    ‖inverse f y‖ ≤ ∫ x, ‖f x‖ := by
  unfold inverse
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]

private theorem iterated_support (f : ℝ → ℂ) (i : ℕ) :
    tsupport (iteratedDeriv i f) ⊆ tsupport f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

private theorem pow_inverse_le {f : ℝ → ℂ} (hc : ContDiff ℝ 4 f)
    (hk : HasCompactSupport f) (y : ℝ) :
    |y|^4 * ‖inverse f y‖ ≤ ∫ x, ‖iteratedDeriv 4 f x‖ := by
  have hi (i : ℕ) (hi : (i : ℕ∞) ≤ 4) : Integrable (iteratedDeriv i f) := by
    have h : HasCompactSupport (iteratedDeriv i f) :=
      hk.mono' (subset_closure.trans (iterated_support f i))
    have hi' : (i : WithTop ℕ∞) ≤ 4 := WithTop.coe_le_coe.mpr hi
    exact (hc.continuous_iteratedDeriv i hi').integrable_of_hasCompactSupport h
  have hd := Real.fourier_iteratedDeriv (N := 4) (n := 4) hc hi (by norm_num)
  have he (g : ℝ → ℂ) : 𝓕 g (-y) = inverse g y := by
    simpa using fourier_scaled g zero_lt_one (-y)
  have he' := congrFun hd (-y)
  rw [he, he, smul_eq_mul] at he'
  have hb := inverse_le (iteratedDeriv 4 f) y
  erw [he'] at hb
  rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_of_pos Real.pi_pos, mul_one] at hb
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _)
    (by linarith [Real.two_le_pi])) _

/-- The direct and fourth-derivative estimates yield uniform fourth-order decay. -/
theorem inverse_kernel {f : ℝ → ℂ} {K A : ℝ} (hK : 0 < K)
    (hc : ContDiff ℝ 4 f) (hk : HasCompactSupport f)
    (h₀ : (∫ x, ‖f x‖) ≤ A * K)
    (h₄ : K^4 * (∫ x, ‖iteratedDeriv 4 f x‖) ≤ A * K) (y : ℝ) :
    ‖inverse f y‖ ≤ 16 * A * K / (1 + K * |y|)^4 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  by_cases h : K * |y| ≤ 1
  · calc
      _ ≤ (2 : ℝ)^4 * ‖inverse f y‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
      _ ≤ (2 : ℝ)^4 * (A * K) :=
        mul_le_mul_of_nonneg_left ((inverse_le _ _).trans h₀) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ (2 * (K * |y|))^4 * ‖inverse f y‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
      _ = 16 * (K^4 * (|y|^4 * ‖inverse f y‖)) := by ring
      _ ≤ 16 * (A * K) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (pow_inverse_le hc hk y) (by positivity)).trans h₄)
          (by positivity)
      _ = _ := by ring

/-- Four derivatives on the specified set, with the manuscript's scaling. -/
def SymbolBound (K B : ℝ) (s : Set ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ x ∈ s, ContDiffAt ℝ 4 f x ∧
    ∀ i : ℕ, i ≤ 4 → K ^ i * ‖iteratedDeriv i f x‖ ≤ B

private theorem product_smooth {K B D : ℝ} {ψ b : ℝ → ℂ}
    (hψ : SymbolBound K B (tsupport ψ) ψ) (hb : SymbolBound K D (tsupport ψ) b) :
    ContDiff ℝ 4 (ψ * b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact (hψ x hx).1.mul (hb x hx).1
  · have hn : x ∉ tsupport (ψ * b) := fun h => hx (tsupport_mul_subset_left h)
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hn)

private theorem product_scaled {K B D : ℝ} {ψ b : ℝ → ℂ}
    (hK : 0 < K) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hψ : SymbolBound K B (tsupport ψ) ψ) (hb : SymbolBound K D (tsupport ψ) b)
    (i : ℕ) (hi : i ≤ 4) (x : ℝ) :
    K^i * ‖iteratedDeriv i (ψ * b) x‖ ≤ 16 * B * D := by
  by_cases hx : x ∈ tsupport ψ
  · have hi' : (i : WithTop ℕ∞) ≤ 4 :=
      WithTop.coe_le_coe.mpr (ENat.coe_le_coe.mpr hi)
    erw [iteratedDeriv_mul (n := i) ((hψ x hx).1.of_le hi') ((hb x hx).1.of_le hi')]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hK.le _))
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * B * D := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj₁ := (hψ x hx).2 j (hj'.trans hi)
        have hj₂ := (hb x hx).2 (i-j) ((Nat.sub_le _ _).trans hi)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        calc
          _ = (i.choose j : ℝ) * (K^j * ‖iteratedDeriv j ψ x‖) *
              (K^(i-j) * ‖iteratedDeriv (i-j) b x‖) := by
            rw [show K ^ i = K^j * K^(i-j) by rw [← pow_add, Nat.add_sub_of_le hj']]
            ring!
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hj₁ (by positivity)) hj₂
            (by positivity) (by positivity)
      _ = (2 : ℝ)^i * B * D := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        rfl
      _ ≤ _ := by
        have h2 : (2 : ℝ)^i ≤ 16 :=
          (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hi).trans (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hB) hD
  · have hn : x ∉ tsupport (iteratedDeriv i (ψ * b)) := fun h =>
      hx (tsupport_mul_subset_left (iterated_support _ i h))
    have hz : iteratedDeriv i (ψ * b) x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hn).eq_of_nhds
    rw [hz, norm_zero, mul_zero]
    positivity

private theorem product_integral {K B D : ℝ} {ψ b : ℝ → ℂ}
    (hK : 0 < K) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hs : tsupport ψ ⊆ Set.Icc (-(2 * K)) (2 * K))
    (hψ : SymbolBound K B (tsupport ψ) ψ) (hb : SymbolBound K D (tsupport ψ) b)
    (i : ℕ) (hi : i ≤ 4) :
    K^i * (∫ x, ‖iteratedDeriv i (ψ * b) x‖) ≤ (64 * B * D) * K := by
  let F (x : ℝ) := K^i * ‖iteratedDeriv i (ψ * b) x‖
  let S := Set.Icc (-(2 * K)) (2 * K)
  have he (x : ℝ) (hx : x ∉ S) : F x = 0 := by
    have hn : x ∉ tsupport (iteratedDeriv i (ψ * b)) := fun h =>
      hx (hs (tsupport_mul_subset_left (iterated_support _ i h)))
    have hz : iteratedDeriv i (ψ * b) x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hn).eq_of_nhds
    simp only [F, hz, norm_zero, mul_zero]
  have hl : (volume : Measure ℝ) S < ⊤ := isCompact_Icc.measure_lt_top
  have hv : (volume : Measure ℝ).real S = 4 * K := by
    unfold S
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  rw [← integral_const_mul]
  change (∫ x, F x) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  calc
    _ ≤ ‖∫ x in S, F x‖ := le_abs_self _
    _ ≤ 16 * B * D * volume.real S := by
      apply norm_setIntegral_le_of_norm_le_const hl
      intro x _
      rw [Real.norm_of_nonneg (show 0 ≤ F x by unfold F; positivity)]
      exact product_scaled hK hB hD hψ hb i hi x
    _ = _ := by rw [hv]; ring

private theorem product_compact {K : ℝ} {ψ : ℝ → ℂ} (b : ℝ → ℂ)
    (hs : tsupport ψ ⊆ Set.Icc (-(2 * K)) (2 * K)) : HasCompactSupport (ψ * b) :=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (subset_closure.trans hs)).mul_right

/-- The single-band kernel estimate for an arbitrary cutoff and symbol.
Only the outer support bound on the band enters the estimate. -/
theorem real_kernel {K B D : ℝ} {ψ b : ℝ → ℂ}
    (hK : 0 < K) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hs : tsupport ψ ⊆ Set.Icc (-(2 * K)) (2 * K))
    (hψ : SymbolBound K B (tsupport ψ) ψ) (hb : SymbolBound K D (tsupport ψ) b)
    (y : ℝ) :
    ‖inverse (ψ * b) y‖ ≤ 1024 * B * D * K / (1 + K * |y|)^4 := by
  have h₀ := product_integral hK hB hD hs hψ hb 0 (by decide)
  rw [iteratedDeriv_zero, pow_zero, one_mul] at h₀
  have h₄ := product_integral hK hB hD hs hψ hb 4 le_rfl
  have h := inverse_kernel hK (product_smooth hψ hb) (product_compact b hs) h₀ h₄ y
  rwa [show 16 * (64 * B * D) = 1024 * B * D by ring] at h

/-! ## The full grid estimate on a real frequency band -/

/-- The cutoff is placed outside the modulated grid sum. -/
def spectrum {n : ℕ} (ψ : ℝ → ℂ) (b : ℤ × Fin n → ℝ → ℂ) (t : ℝ) : ℂ :=
  ψ t * ((n : ℂ)⁻¹ * ∑' p, phase (grid p) t * b p t)

private theorem spectrum_eq {n : ℕ} (ψ : ℝ → ℂ) (b : ℤ × Fin n → ℝ → ℂ) (t : ℝ) :
    spectrum ψ b t = (n : ℂ)⁻¹ * ∑' p, phase (grid p) t * (ψ * b p) t := by
  rw [spectrum, mul_left_comm, ← tsum_mul_left (a := ψ t)]
  congr 1
  apply tsum_congr
  intro p
  rw [Pi.mul_apply, mul_left_comm]

/-- The inverse transform of the modulated grid sum is the sum of translates.
The summability hypothesis is on the L¹ norms of the cutoff symbols. -/
theorem inverse_spectrum {n : ℕ} {ψ : ℝ → ℂ} {b : ℤ × Fin n → ℝ → ℂ}
    (hc : ∀ p, Continuous (ψ * b p)) (hk : HasCompactSupport ψ)
    (hs : Summable fun p => ∫ t, ‖(ψ * b p) t‖) (y : ℝ) :
    inverse (spectrum ψ b) y =
      (n : ℂ)⁻¹ * ∑' p, inverse (ψ * b p) (y - grid p) := by
  let E (z t : ℝ) := Complex.exp (↑(2 * Real.pi * z * t) * Complex.I)
  let F (p : ℤ × Fin n) (t : ℝ) := (ψ * b p) t * E (y - grid p) t
  have hi (p : ℤ × Fin n) : Integrable (F p) :=
    integrable_inverse_kernel (hc p) hk.mul_right (y - grid p)
  have hm : Summable (fun p => ∫ t, ‖F p t‖) := by
    simpa only [F, E, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using hs
  change (∫ t, spectrum ψ b t * E y t) = (n : ℂ)⁻¹ * ∑' p, ∫ t, F p t
  rw [integral_tsum_of_summable_integral_norm hi hm]
  erw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [spectrum_eq, mul_assoc, ← tsum_mul_right]
  congr 1
  apply tsum_congr
  intro p
  have he : phase (grid p) t * E y t = E (y - grid p) t := by
    unfold phase E
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  dsimp only [F]
  rw [mul_comm (phase _ _), mul_assoc, he]

/-- The raw series is absolutely convergent on the cutoff support. The cutoff
series is continuous and compactly supported on the entire line. -/
theorem spectrum_regular {n : ℕ} {K B D : ℝ} {ψ : ℝ → ℂ} {b : ℤ × Fin n → ℝ → ℂ}
    (hK : 0 < K) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hs : tsupport ψ ⊆ Set.Icc (-(2 * K)) (2 * K))
    (hψ : SymbolBound K B (tsupport ψ) ψ)
    (hb : ∀ p, SymbolBound K (D / (1 + |(p.1 : ℝ)|)^2) (tsupport ψ) (b p)) :
    (∀ t ∈ tsupport ψ, Summable fun p => ‖phase (grid p) t * b p t‖) ∧
    Continuous (spectrum ψ b) ∧ HasCompactSupport (spectrum ψ b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    apply (summable_grid_majorant n D).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    rw [norm_mul, norm_phase, one_mul]
    simpa only [pow_zero, one_mul, iteratedDeriv_zero] using (hb p t ht).2 0 (by decide)
  · let F (p : ℤ × Fin n) (t : ℝ) := phase (grid p) t * (ψ * b p) t
    have hc (p) : Continuous (F p) := by
      have h : Continuous (fun t => phase (grid p) t) := by unfold phase; fun_prop
      exact h.mul (product_smooth hψ (hb p)).continuous
    have hu (p : ℤ × Fin n) (t : ℝ) : ‖F p t‖ ≤ 16 * B * D / (1 + |(p.1 : ℝ)|)^2 := by
      unfold F
      rw [norm_mul, norm_phase, one_mul, mul_div_assoc]
      simpa only [pow_zero, one_mul, iteratedDeriv_zero] using
        product_scaled hK hB (by positivity) hψ (hb p) 0 (by decide) t
    simp_rw [show spectrum ψ b = fun t => (n : ℂ)⁻¹ * ∑' p, F p t from funext (spectrum_eq ψ b)]
    exact continuous_const.mul (continuous_tsum hc (summable_grid_majorant _ _) hu)
  · exact product_compact (fun t => (n : ℂ)⁻¹ * ∑' p, phase (grid p) t * b p t) hs

/-- The grid estimate with fourth-order symbol bounds. The cutoff constant is B.
No restriction is imposed on the symbols away from the support of the cutoff. -/
theorem real_grid {n : ℕ} [NeZero n] {K B D : ℝ} {ψ : ℝ → ℂ} {b : ℤ × Fin n → ℝ → ℂ}
    (hK : 1 ≤ K) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hs : tsupport ψ ⊆ Set.Icc (-(2 * K)) (2 * K))
    (hψ : SymbolBound K B (tsupport ψ) ψ)
    (hb : ∀ p, SymbolBound K (D / (1 + |(p.1 : ℝ)|)^2) (tsupport ψ) (b p))
    (y : ℝ) :
    (1 + |y|)^2 * ‖inverse (spectrum ψ b) y‖ ≤ 8192 * B * D * (1 + K / n) := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hk : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (subset_closure.trans hs)
  have hi : Summable fun p => ∫ t, ‖(ψ * b p) t‖ := by
    apply (summable_grid_majorant n (64 * B * D * K)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro p
    have h := product_integral hK' hB (by positivity) hs hψ (hb p) 0 (by decide)
    rw [pow_zero, one_mul, iteratedDeriv_zero, ← mul_div_assoc, div_mul_eq_mul_div] at h
    exact h
  rw [inverse_spectrum (fun p => (product_smooth hψ (hb p)).continuous) hk hi]
  have hu (p : ℤ × Fin n) : ‖inverse (ψ * b p) (y - grid p)‖ ≤
      1024 * B * D / (1 + |(p.1 : ℝ)|)^2 * K / (1 + K * |y - grid p|)^4 := by
    rw [mul_div_assoc (1024 * B) D]
    exact real_kernel hK' hB (by positivity) hs hψ (hb p) (y - grid p)
  have h := (weighted_grid_bound hK (by positivity) y
    (fun p => inverse (ψ * b p) (y - grid p)) hu).2
  rwa [show 8 * (1024 * B * D) = 8192 * B * D by ring] at h

end MellinSampling

end

#print axioms MellinSampling.integrable_inverse_kernel
#print axioms MellinSampling.gridIndex_apply
#print axioms MellinSampling.grid_eq
#print axioms MellinSampling.fourier_scaled
#print axioms MellinSampling.sampling
#print axioms MellinSampling.finite_shifts
#print axioms MellinSampling.summable_synthesis
#print axioms MellinSampling.summable_grid_majorant
#print axioms MellinSampling.summable_of_sample_bound
#print axioms MellinSampling.sampling_of_bound
#print axioms MellinSampling.weighted_sampling
#print axioms MellinSampling.continuous_periodization
#print axioms MellinSampling.alias_zero
#print axioms MellinSampling.aliases_eq_cutoff
#print axioms MellinSampling.norm_displacement
#print axioms MellinSampling.level_sampling
#print axioms MellinSampling.level_aliases
#print axioms MellinSampling.lattice
#print axioms MellinSampling.grid_kernel_bound
#print axioms MellinSampling.weighted_grid_bound
#print axioms MellinSampling.inverse_kernel
#print axioms MellinSampling.real_kernel
#print axioms MellinSampling.inverse_spectrum
#print axioms MellinSampling.spectrum_regular
#print axioms MellinSampling.real_grid
