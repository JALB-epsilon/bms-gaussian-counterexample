import ExplicitRows

/-!
# Bracket integrals in the scaled variable

The dilation and the side translation give the mass formula on every
coset. The multiplier identity is used only on the interval where Φ
can be nonzero.
-/

namespace AbsoluteMoment.Atomic
open MeasureTheory Set
open scoped Real ComplexConjugate
noncomputable section

variable {σ W c : ℝ} {Φ : ℝ → ℝ} {G : ℝ → ℂ} {ν : ℝ → FiveResidue → ℝ}

def inverseRow (F : ℝ → ℂ) (y : ℝ) : ℂ :=
  ((1 / (2*π) : ℝ) : ℂ) * ∫ w, phase (-w) y * F w

def scaledCentral (σ : ℝ) (Φ : ℝ → ℝ) (v : ℝ) : ℝ := Φ (σ*v)

def scaledSide (σ δ : ℝ) (G : ℝ → ℂ) (v : ℝ) : ℂ :=
  (δ : ℂ) * G (σ * (v - π/2))

def modulatedProfile (Φ M : ℝ → ℝ) (w : ℝ) : ℂ :=
  ((M w * w^2 * Φ w : ℝ) : ℂ)

theorem scaledCentral_data (hσ : 0 < σ) (hW : W < σ)
    (hc : Continuous Φ) (ho : Φ 0 = 1) (he : ∀ w, Φ (-w) = Φ w)
    (hs : ∀ w, W < |w| → Φ w = 0) : CentralData (scaledCentral σ Φ) where
  continuous := by unfold scaledCentral; fun_prop
  origin := by simp [scaledCentral, ho]
  even v := by rw [scaledCentral, mul_neg, he, scaledCentral]
  support v hv := by
    apply hs
    rw [abs_mul, abs_of_pos hσ]
    exact hW.trans_le (le_mul_of_one_le_right hσ.le hv)

theorem scaledCentral_support (hσ : 0 < σ) (hs : ∀ w, W < |w| → Φ w = 0)
    (v : ℝ) (hv : W/σ < |v|) : scaledCentral σ Φ v = 0 := by
  apply hs
  rwa [abs_mul, abs_of_pos hσ, mul_comm, ← div_lt_iff₀ hσ]

theorem scaledSide_data (hσ : 3 ≤ σ) (δ : ℝ) (hc : Continuous G)
    (hs : ∀ w, 1 < |w| → G w = 0) : SideData (scaledSide σ δ G) where
  continuous := by unfold scaledSide; fun_prop
  support v hv := by
    have hu : 1 < |σ * (v - π/2)| := by
      rw [abs_mul, abs_of_pos (show 0 < σ by linarith)]
      have h : 1/3 < |v - π/2| := by
        by_contra! h
        rcases abs_le.mp h with ⟨h1,h2⟩
        exact hv ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_lt_d2]⟩
      nlinarith
    rw [scaledSide, hs _ hu, mul_zero]

private theorem dilation_phase (hσ : 0 < σ) (v x : ℝ) :
    phase (-(σ*v)) (x/σ) = phase (-v) x := by
  unfold phase
  push_cast
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']

/-- Unscaled and scaled inverse integral conventions agree under dilation. -/
theorem inverseRow_scale (hσ : 0 < σ) (F : ℝ → ℂ) (x : ℝ) :
    ((σ/(2*π) : ℝ) : ℂ) * (∫ v : ℝ, phase (-v) x * F (σ*v)) = inverseRow F (x/σ) := by
  have he : (∫ v : ℝ, phase (-v) x * F (σ*v)) =
      ((σ⁻¹ : ℝ) : ℂ) * (∫ w : ℝ, phase (-w) (x/σ) * F w) := by
    have hm := Measure.integral_comp_mul_left (fun w => phase (-w) (x/σ) * F w) σ
    simp only [dilation_phase hσ, abs_of_pos (inv_pos.mpr hσ)] at hm
    erw [Complex.real_smul] at hm
    exact hm
  rw [he, inverseRow]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']

theorem centralBracket_scale (hσ : 0 < σ) (Φ : ℝ → ℝ) (j : FiveResidue × ℤ) :
    centralBracket σ (scaledCentral σ Φ) j =
      (inverseRow (fun w => (Φ w : ℂ)) (loc fiveRep j / σ)).re := by
  rw [← inverseRow_scale hσ, Complex.re_ofReal_mul]
  rfl

theorem residueBracket_scale (hσ : 0 < σ) (M : FiveResidue → ℝ → ℝ)
    (hsupp : ∀ w, W < |w| → Φ w = 0)
    (hm : ∀ u w, |w| ≤ W → ν (w/σ) u / ν 0 u = 1 + c * w^2 * M u w)
    (j : FiveResidue × ℤ) :
    residueBracket σ (scaledCentral σ Φ) ν j =
      c * (inverseRow (modulatedProfile Φ (M j.1)) (loc fiveRep j / σ)).re := by
  let x := loc fiveRep j
  have he (v : ℝ) :
      phase (-v) x * (scaledCentral σ Φ v : ℂ) *
        ((ν v j.1 / ν 0 j.1 - 1 : ℝ) : ℂ) =
      (c : ℂ) * (phase (-v) x * modulatedProfile Φ (M j.1) (σ*v)) := by
    rcases le_or_gt |σ*v| W with h | h
    · have he' := hm j.1 (σ*v) h
      rw [mul_div_cancel_left₀ _ hσ.ne'] at he'
      rw [he', add_sub_cancel_left, scaledCentral, modulatedProfile]
      push_cast
      ring
    · simp [hsupp _ h, scaledCentral, modulatedProfile]
  unfold residueBracket
  change σ/(2*π) * (∫ v : ℝ, phase (-v) x * (scaledCentral σ Φ v : ℂ) *
    ((ν v j.1 / ν 0 j.1 - 1 : ℝ) : ℂ)).re =
    c * (inverseRow (modulatedProfile Φ (M j.1)) (x/σ)).re
  simp_rw [he]
  erw [integral_const_mul, ← inverseRow_scale hσ]
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact mul_left_comm _ _ _


private theorem translation_phase (v x a : ℝ) :
    phase (-v) x = phase (-a) x * phase (-(v-a)) x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem translated_inverseRow (hσ : 0 < σ) (δ : ℝ) (G : ℝ → ℂ) (x : ℝ) :
    ((σ/(2*π) : ℝ) : ℂ) * (∫ v : ℝ, phase (-v) x * scaledSide σ δ G v) =
    (δ : ℂ) * (phase (-(π/2)) x * inverseRow G (x/σ)) := by
  let f (v : ℝ) := phase (-v) x * G (σ*v)
  have he (v : ℝ) :
      phase (-v) x * scaledSide σ δ G v =
      ((δ : ℂ) * phase (-(π/2)) x) * f (v - π/2) := by
    rw [translation_phase v x (π/2), scaledSide]
    dsimp [f]
    ring
  simp_rw [he]
  erw [integral_const_mul, integral_sub_right_eq_self f (π/2), ← inverseRow_scale hσ]
  change ((σ/(2*π) : ℝ) : ℂ) * ((δ * phase (-(π/2)) x) * ∫ v, f v) =
    δ * (phase (-(π/2)) x * (((σ/(2*π) : ℝ) : ℂ) * ∫ v, f v))
  ring

theorem sideBracket_scale (hσ : 0 < σ) (δ : ℝ) (G : ℝ → ℂ) (j : FiveResidue × ℤ) :
    sideBracket σ (scaledSide σ δ G) j =
      2 * δ * (phase (-(π/2)) (loc fiveRep j) * inverseRow G (loc fiveRep j / σ)).re := by
  have h := congrArg Complex.re (translated_inverseRow hσ δ G (loc fiveRep j))
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  rw [sideBracket, mul_assoc, h, mul_assoc]

theorem sideBracket_norm (hσ : 0 < σ) (δ : ℝ) (G : ℝ → ℂ) (j : FiveResidue × ℤ) :
    |sideBracket σ (scaledSide σ δ G) j| ≤
      2 * |δ| * ‖inverseRow G (loc fiveRep j / σ)‖ := by
  have hphase : ‖phase (-(π/2)) (loc fiveRep j)‖ = 1 := by
    simpa [phase] using Complex.norm_exp_ofReal_mul_I (-(π/2) * loc fiveRep j)
  rw [sideBracket_scale hσ, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hphase, one_mul])

theorem residueBracket_norm (hσ : 0 < σ) (M : FiveResidue → ℝ → ℝ)
    (hsupp : ∀ w, W < |w| → Φ w = 0)
    (hm : ∀ u w, |w| ≤ W → ν (w/σ) u / ν 0 u = 1 + c * w^2 * M u w)
    (j : FiveResidue × ℤ) :
    |residueBracket σ (scaledCentral σ Φ) ν j| ≤
      |c| * ‖inverseRow (modulatedProfile Φ (M j.1)) (loc fiveRep j / σ)‖ := by
  rw [residueBracket_scale hσ M hsupp hm, abs_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg c)


/-- Complex inverse profile of an even real function has zero imaginary part. -/
theorem inverseRow_real (Φ : ℝ → ℝ) (he : ∀ w, Φ (-w) = Φ w) (y : ℝ) :
    ((inverseRow (fun w => (Φ w : ℂ)) y).re : ℂ) =
      inverseRow (fun w => (Φ w : ℂ)) y := by
  let f (v : ℝ) := phase (-v) y * (Φ v : ℂ)
  have hs (v : ℝ) : f (-v) = conj (f v) := by
    unfold f phase
    rw [he, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]
  have hf : conj (∫ v, f v) = ∫ v, f v := by
    erw [← integral_conj (f := f)]
    simpa only [hs] using integral_neg_eq_self f volume
  rw [← Complex.conj_eq_iff_re, inverseRow, map_mul, Complex.conj_ofReal]
  exact congrArg (fun z => ((1/(2*π) : ℝ) : ℂ) * z) hf

#print axioms scaledCentral_data
#print axioms scaledSide_data
#print axioms centralBracket_scale
#print axioms residueBracket_scale
#print axioms sideBracket_scale
#print axioms sideBracket_norm
#print axioms residueBracket_norm
#print axioms inverseRow_real

end
end AbsoluteMoment.Atomic
