import PhysicalBounds

/-!
# Absolute moments of real order

Section 2.3 uses integer orders for the Taylor coefficients. The same
positive masses give finite moments of every real order below the cutoff.
For a tail exponent m and moment order s, the summable power is m − s.
-/

noncomputable section
namespace AbsoluteMoment.Atomic
open MeasureTheory
open scoped ENNReal

private lemma integer_tail {a : ℝ} (ha : 1 < a) :
    Summable (fun k : ℤ => 1 / (1 + |(k : ℝ)|)^a) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.mpr ha)
  apply Summable.of_nat_of_neg
  · simpa [add_comm] using h
  · simpa [add_comm] using h

variable {m r : ℕ} {σ : ℝ} {b : Budget m r} {B E D : Site → ℝ}
  {w : FiveResidue → ℝ}

/-- A uniform bound for a fixed residue class and real moment order. -/
private lemma pointwise (h : Decay σ b B E D) (hσ : 1 ≤ σ)
    {s a : ℝ} (hs : 0 ≤ s) (ha : 1 < a) (he : s+a = (m:ℝ)) (j : Site) :
    B j * |loc fiveRep j| ^ s ≤
      (b.M * (σ^s * (2*σ)^a)) * (1 / (1 + |(j.2:ℝ)|)^a) := by
  have hσ0 : 0 < σ := by linarith
  have hr := radius_pos hσ0 j
  have hB := h.positive hσ0 j
  have hb := (le_div_iff₀ (by positivity : 0 < radius σ j ^ m)).mp (h.upper j)
  have hx : |loc fiveRep j| ≤ σ * radius σ j := by linarith [loc_bound hσ j]
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  calc
    _ ≤ B j * (σ * radius σ j)^s * (2*σ*radius σ j)^a := by
      apply mul_le_mul _ (Real.rpow_le_rpow (by positivity) (integer_bound hσ j)
        (by linarith)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hx hs) hB.le
    _ = B j * (radius σ j)^m * (σ^s * (2*σ)^a) := by
      rw [Real.mul_rpow hσ0.le hr.le, Real.mul_rpow (by positivity) hr.le,
        ← Real.rpow_natCast (radius σ j) m, ← he, Real.rpow_add hr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

/-- Real absolute moments for the rescaled law built from the Fourier rows. -/
theorem Decay.real_moments (h : Decay σ b B E D) (hσ : 1 ≤ σ)
    (hw : ∀ u, 0 < w u) (hsum : Summable w)
    {s : ℝ} (hs : 0 ≤ s) (hlt : s+1 < (m:ℝ)) :
    Integrable (fun x : ℝ => |x|^s)
      ((massMeasure (loc fiveRep) (atomicWeights w B E D)).map (fun t => σ⁻¹*t)) := by
  let a := (m:ℝ) - s
  have ha : 1 < a := by dsimp [a]; linarith
  have hσ0 : 0 < σ := by linarith
  have hM := b.Mpos
  have hp := h.mass_pos hσ0 hw
  let L := b.M * (σ^s * (2*σ)^a)
  have hprod := hsum.mul_of_nonneg ((integer_tail ha).mul_left L)
    (fun i => (hw i).le)
    (fun j => show 0 ≤ L * (1 / (1 + |(j:ℝ)|)^a) by unfold L; positivity)
  let p := atomicWeights w B E D
  have hnon : ∀ j, 0 ≤ p j * |loc fiveRep j|^s :=
    fun j => mul_nonneg (hp j).le (by positivity)
  have hseries : Summable (fun j => p j * |loc fiveRep j| ^ s) := by
    apply (hprod.mul_left (3/2:ℝ)).of_nonneg_of_le hnon
    intro j
    calc
      _ ≤ 3/2 * (w j.1 * B j) * |loc fiveRep j| ^ s :=
        mul_le_mul_of_nonneg_right (h.bracket hσ0 hw j).2 (by positivity)
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pointwise h hσ hs ha (by dsimp [a];ring) j)
            (hw j.1).le) (by norm_num)
  have hcont : Continuous (fun x : ℝ => |x| ^ s) := by fun_prop (disch := assumption)
  have hi : Integrable (fun x : ℝ => |x|^s) (massMeasure (loc fiveRep) p) := by
    rw [Integrable, and_iff_right hcont.aestronglyMeasurable, hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      massMeasure, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have hpos : ∀ j, 0 ≤ p j := fun j => (hp j).le
    simp_rw [← ENNReal.ofReal_mul (hpos _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnon hseries]
    exact ENNReal.ofReal_lt_top
  rw [integrable_map_measure hcont.aestronglyMeasurable (by fun_prop)]
  simpa only [Function.comp_def, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    using hi.const_mul (|σ⁻¹|^s)

#print axioms Decay.real_moments
end AbsoluteMoment.Atomic
