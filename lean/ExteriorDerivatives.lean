import ExteriorRate

/-!
# Scaled derivatives of the exterior factors

The inverse envelope costs at most four powers of K v∞. The exponential
with the common phase removed costs at most four powers of K(1+|U|).
Each factor retains its pointwise magnitude, so the envelope's
exponential decay is available after the product rule.
-/
open Set Real Complex Filter MeasureTheory
open SectionNine UnitDensity
open SectionFive (Scale)
open AtomicMellin (Sites rho Units₅ step padicZ displacement siteWeight)
open scoped AtomicMellin Topology ComplexConjugate ContDiff
noncomputable section
namespace SectionSeven.ExteriorRate

variable {S : Scale} {s : S.Signs} {J : ℝ} {δ : S.Shift}

def size (S : Scale) := (S.N:ℝ)^(1/25:ℝ)
def invEnv (S : Scale) (x : ℝ) := 1 / envelope S.W S.v x
def invProfile (S : Scale) : Profile := fun x => ↑(invEnv S x)
def carrier (U : ℝ) (z : ℂ) : Profile := fun x => ContinuousMellin.twist x U * exponential z x

lemma size_one (S : Scale) : 1 ≤ size S :=
  Real.one_le_rpow (by linarith [S.real_large]) (by norm_num)
lemma size_pos (S : Scale) : 0 < size S := zero_lt_one.trans_le (size_one S)
lemma size_power (S : Scale) : size S^8 ≤ (S.N:ℝ) := by
  rw [size,← Real.rpow_mul_natCast S.real_pos.le]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith [S.real_large] : 1≤(S.N:ℝ))
    (by norm_num : (1:ℝ)/25 * (8:ℕ) ≤ 1)).trans_eq (Real.rpow_one _)

lemma invEnv_smooth (S : Scale) : ContDiff ℝ ∞ (invEnv S) :=
  contDiff_const.div S.envelope_smooth (fun x => (S.envelope_pos x).ne')

lemma invProfile_smooth (S : Scale) : ContDiff ℝ 4 (invProfile S) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_infty.mp (invEnv_smooth S) 4)

lemma invProfile_iterated (S : Scale) (i : ℕ) :
    iteratedDeriv i (invProfile S) = fun x => (↑(iteratedDeriv i (invEnv S) x):ℂ) := by
  induction i with
  | zero => rw [iteratedDeriv_zero,iteratedDeriv_zero]; rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    simp only [iteratedDeriv_succ]
    have hd := (contDiff_infty.mp (invEnv_smooth S) (i+1)).differentiable_iteratedDeriv' i
    exact funext fun ξ => (hd ξ).hasDerivAt.ofReal_comp.deriv

lemma invEnv_bound (S : Scale) (k : ℕ) (x : ℝ) (i : ℕ) (hi : i ≤ 4) :
    dyad k ^ i * |iteratedDeriv i (invEnv S) x| ≤
      (17*1)^(i+1) * (dyad k*(2*π*S.vInf))^i * invEnv S x := by
  have hp := S.envelope_pos x
  have hd := dyad_pos k
  have hn := S.vInf_pos
  have he : invEnv S * envelope S.W S.v = fun _ => (1:ℝ) := by
    funext y
    rw [Pi.mul_apply,invEnv,div_mul_cancel₀ _ (S.envelope_pos y).ne']
  refine Scale.quotient_bound hd.le le_rfl (by positivity)
    (show 0 ≤ invEnv S x by unfold invEnv; positivity)
    (contDiff_infty.mp (invEnv_smooth S) 4) (contDiff_infty.mp S.envelope_smooth 4) hp ?_ ?_ i hi
  · intro j _
    rw [one_mul,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (S.envelope_deriv x j) (by positivity)
  intro j _
  rw [he,iteratedDeriv_const,one_mul,invEnv,mul_assoc,div_mul_cancel₀ _ hp.ne']
  split
  · next hj => simp [hj]
  simp only [abs_zero,mul_zero,mul_one]
  positivity

lemma inv_scaled (hS : S.Ready) (k : ℕ) (x : ℝ) :
    ScaledAt k (17^5 * (8*dyad k*size S)^4 * invEnv S x) (invProfile S) x := by
  have hd := dyad_pos k
  have hn := S.vInf_pos
  have hx : 0 ≤ invEnv S x := one_div_nonneg.mpr (S.envelope_pos x).le
  have hu : dyad k * (2*π*S.vInf) ≤ 8*dyad k*size S := by
    have hh : S.vInf ≤ size S := hS.vInf_le
    have ht := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hn.le
    exact (mul_le_mul_of_nonneg_left (by linarith : 2*π*S.vInf ≤ 8*size S) hd.le).trans_eq
      (by ring)
  have h1 : 1 ≤ 8*dyad k*size S := one_le_mul_of_one_le_of_one_le
    (by linarith [dyad_one k]) (size_one S)
  intro i hi
  rw [invProfile_iterated,Complex.norm_real,Real.norm_eq_abs]
  refine (invEnv_bound S k x i hi).trans ?_
  rw [mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤17) (by omega : i+1≤5))
    ((pow_le_pow_left₀ (by positivity) hu i).trans (pow_le_pow_right₀ h1 hi))
    (by positivity) (by positivity)) hx

lemma carrier_eq (U : ℝ) (z : ℂ) :
    carrier U z = fun x => (↑(Real.exp (-a*U)):ℂ) * exponential (z-U) x := by
  funext x
  unfold carrier ContinuousMellin.twist exponential affine
  rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma carrier_smooth (U : ℝ) (z : ℂ) : ContDiff ℝ 4 (carrier U z) := by
  rw [carrier_eq]
  exact contDiff_const.mul (exponential_smooth _)

lemma scaled_const_mul {k : ℕ} {x C : ℝ} {f : Profile} (hf : ContDiff ℝ 4 f)
    (h : ScaledAt k C f x) (c : ℂ) :
    ScaledAt k (‖c‖*C) (fun x => c*f x) x := by
  intro i hi
  erw [iteratedDeriv_const_mul c (hf.contDiffAt.of_le (small_order hi)),norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)

lemma carrier_scaled (h : S.Ready) {z : ℂ} (hz : ‖z‖ ≤ 3) (k : ℕ) (x : ℝ) :
    ScaledAt k (4096*(5*dyad k*size S)^4 * Real.exp ((affine x*z).re)) (carrier S.U z) x := by
  rw [carrier_eq]
  refine (scaled_const_mul (exponential_smooth _) (exponential_scaled _ _ _) _).mono ?_
  have hs := size_pos S
  have hd := dyad_pos k
  have hu : -S.U ≤ size S := h.U_le.trans (Real.rpow_le_rpow_of_exponent_le
    (by linarith [S.real_large]) (by norm_num))
  have he : ‖z-(S.U:ℂ)‖ ≤ 4*size S := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg h.U_neg]
    linarith [size_one S]
  have hm : 1+dyad k*‖z-(S.U:ℂ)‖ ≤ 5*dyad k*size S := by
    have hh := one_le_mul_of_one_le_of_one_le (dyad_one k) (size_one S)
    linarith [mul_le_mul_of_nonneg_left he hd.le]
  rw [Complex.norm_of_nonneg (Real.exp_pos _).le,mul_left_comm,← Real.exp_add]
  have hr : -a*S.U + (affine x*(z-(S.U:ℂ))).re = (affine x*z).re := by
    rw [affine_re,affine_re]
    simp
    ring
  rw [hr]
  gcongr

#print axioms inv_scaled
#print axioms carrier_scaled
end SectionSeven.ExteriorRate
