import NineBands

/-!
# The convolution estimate on one band

The inverse transform of a product is the convolution of the individual
transforms. Two of the four powers of decay absorb translation of the
output weight. The other two give a scale-independent integral.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section

def osc (y t : ℝ) := Complex.exp (↑(2*π*y*t)*Complex.I)

@[simp] theorem norm_osc (y t : ℝ) : ‖osc y t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem osc_add (x y t : ℝ) : osc (y+x) t = osc y t * osc t x := by
  unfold osc
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem inverse_fourier (f : Profile) (x : ℝ) :
    𝓕⁻ f x = MellinSampling.inverse f x := by
  rw [Real.fourierInv_eq_fourier_neg,fourier_of_inverse,neg_neg]

variable {f g : Profile} {K M D : ℝ}

theorem inverse_product (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable f) (hj : Integrable g) (ht : Integrable (𝓕 f)) (y : ℝ) :
    MellinSampling.inverse (f * g) y =
      ∫ x, 𝓕 f x * MellinSampling.inverse g (y+x) := by
  let F (x t : ℝ) := 𝓕 f x * (g t * osc (y+x) t)
  have hc : Continuous (Function.uncurry F) := by
    have hh : Continuous (fun p : ℝ × ℝ => osc (y+p.1) p.2) := by
      unfold osc
      fun_prop
    exact ((fourier_cont hi).comp continuous_fst).mul ((hg.comp continuous_snd).mul hh)
  have ha : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (ht.norm.mul_prod hj.norm).mono' hc.aestronglyMeasurable
    filter_upwards with p
    simp only [Function.uncurry,F,norm_mul,norm_osc,mul_one,le_refl]
  have he (t : ℝ) : (∫ x, F x t) = f t * g t * osc y t := by
    calc
      _ = (∫ x, 𝓕 f x * osc t x) * (g t * osc y t) := by
        erw [←integral_mul_const]
        apply integral_congr_ae
        filter_upwards with x
        unfold F
        rw [osc_add]
        ring
      _ = _ := by
        change MellinSampling.inverse (𝓕 f) t * _ = _
        rw [← inverse_fourier, hi.fourierInv_fourier_eq ht hf.continuousAt,mul_assoc]
  calc
    _ = ∫ t, ∫ x, F x t := by simp only [he,MellinSampling.inverse,Pi.mul_apply,osc]
    _ = ∫ x, ∫ t, F x t := (integral_integral_swap (f:=F) ha).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      unfold F
      erw [integral_const_mul]
      rfl

def scaledDecay (K x : ℝ) := K * decay (K*x)
def decayMass := ∫ x, decay x

theorem decayMass_nonneg : 0 ≤ decayMass := integral_nonneg (fun x => (decay_pos x).le)

theorem scaledDecay_eq (hK : 0 ≤ K) (x : ℝ) :
    scaledDecay K x = K / (1 + K*|x|)^2 := by
  rw [scaledDecay,decay,abs_mul,abs_of_nonneg hK,mul_one_div]

theorem scaledDecay_integrable (hK : 1 ≤ K) : Integrable (scaledDecay K) := by
  have hc : Continuous (scaledDecay K) := by
    have hh : Continuous decay := by
      unfold decay
      fun_prop (disch := intros; positivity)
    exact continuous_const.mul (hh.comp (continuous_const.mul continuous_id))
  refine (integrable_decay.const_mul K).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  have hp : 0 < K := zero_lt_one.trans_le hK
  rw [scaledDecay_eq hp.le, Real.norm_of_nonneg (by positivity),decay,mul_one_div]
  gcongr
  exact le_mul_of_one_le_left (abs_nonneg _) hK

theorem scaledDecay_mass (hK : 0 < K) : (∫ x, scaledDecay K x) = decayMass := by
  unfold scaledDecay decayMass
  rw [integral_const_mul, Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hK),
    smul_eq_mul,mul_inv_cancel_left₀ hK.ne']

theorem bracket_translate (hK : 1 ≤ K) (x y : ℝ) :
    1+|y| ≤ (1+K*|x|)*(1+|y+x|) := by
  have hx := le_mul_of_one_le_left (abs_nonneg x) hK
  have hy := abs_sub (y+x) x
  rw [add_sub_cancel_right] at hy
  nlinarith [mul_nonneg (show 0 ≤ K*|x| by linarith [abs_nonneg x]) (abs_nonneg (y+x))]

theorem product_bound (hK : 1 ≤ K) (hM : 0 ≤ M) (hD : 0 ≤ D) (x y : ℝ) :
    M * K / (1+K*|x|)^4 * (D/(1+|y+x|)^2) ≤
      (M * D / (1+|y|)^2) * scaledDecay K x := by
  have h0 := zero_lt_one.trans_le hK
  rw [scaledDecay_eq h0.le,div_mul_div_comm,div_mul_div_comm,
    show M*K*D=M*D*K by ring]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc
    _ ≤ ((1+K*|x|)*(1+|y+x|))^2 * (1+K*|x|)^2 := by
      gcongr
      exact bracket_translate hK _ _
    _ = _ := by ring

theorem single_band (hK : 1 ≤ K) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport f)
    (hd : HasCompactSupport g)
    (hb : ∀ x, ‖MellinSampling.inverse f x‖ ≤ M*K/(1+K*|x|)^4)
    (he : ∀ x, ‖MellinSampling.inverse g x‖ ≤ D/(1+|x|)^2) (y : ℝ) :
    ‖MellinSampling.inverse (f * g) y‖ ≤ M*D*decayMass / (1+|y|)^2 := by
  have h0 := zero_lt_one.trans_le hK
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hc
  have hj : Integrable g := hg.integrable_of_hasCompactSupport hd
  have hu (x : ℝ) : ‖𝓕 f x‖ ≤ M*K/(1+K*|x|)^4 := by
    rw [fourier_of_inverse]
    simpa using hb (-x)
  have ht : Integrable (𝓕 f) := by
    refine ((scaledDecay_integrable hK).const_mul M).mono' (fourier_cont hi).aestronglyMeasurable ?_
    filter_upwards with x
    rw [scaledDecay_eq h0.le,← mul_div_assoc]
    exact (hu x).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by simp [mul_nonneg h0.le (abs_nonneg x)]) (by decide : 2 ≤ 4)))
  rw [inverse_product hf hg hi hj ht]
  have h : ∀ᵐ x : ℝ, ‖𝓕 f x * MellinSampling.inverse g (y+x)‖ ≤
      (M*D/(1+|y|)^2) * scaledDecay K x := by
    filter_upwards with x
    rw [norm_mul]
    exact (mul_le_mul (hu _) (he _) (norm_nonneg _) (by positivity)).trans
      (product_bound hK hM hD x y)
  apply (norm_integral_le_of_norm_le ((scaledDecay_integrable hK).const_mul _) h).trans
  rw [integral_const_mul,scaledDecay_mass h0]
  exact le_of_eq (by ring)

#print axioms single_band

end
end SectionNine

