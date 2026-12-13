import SevenSymbols
import OtherBounds

/-!
# Exact factorization of the symbols on a grid

The sign τ in the factorization is free. At a site we choose the sign
of the site. For the other representatives we may choose the sign of the
frequency. This isolates the common branch probability P and leaves one
exponential with a small or favorably signed residual.
-/
open Set Real Complex Filter MeasureTheory
open SectionNine UnitDensity
open SectionFive (Scale)
open AtomicMellin (Sites rho Units₅ step padicZ displacement)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionSeven

/-- sξ in the manuscript. -/
def affine (ξ : ℝ) : ℂ := -(a:ℂ) + (↑(2*π*ξ):ℂ)*I

def exponential (z : ℂ) : Profile := fun ξ => cexp (affine ξ * z)

lemma affine_eq {J : ℝ} (hJ : 0 < J) (ξ : ℝ) :
    ContinuousMellin.s J (step 5 J) ξ = affine ξ := by
  rw [ContinuousMellin.s,step,mul_div_cancel₀ _ hJ.ne',affine,a]
  norm_num

lemma affine_re (z : ℂ) (ξ : ℝ) : (affine ξ * z).re = -a*z.re - 2*π*ξ*z.im := by
  simp [affine]

lemma exponential_smooth (z : ℂ) : ContDiff ℝ 4 (exponential z) := by
  have hx : ContDiff ℝ 4 (fun x : ℝ => (↑(2*π*x):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact ((contDiff_const.add (hx.mul contDiff_const)).mul contDiff_const).cexp

def slope (z : ℂ) := (↑(2*π):ℂ)*I*z

lemma exponential_deriv (z : ℂ) (x : ℝ) :
    HasDerivAt (exponential z) (exponential z x * slope z) x := by
  have hx := ((hasDerivAt_id' x).const_mul (2*π)).ofReal_comp
  rw [mul_one] at hx
  exact (((hx.mul_const I).const_add (-(a:ℂ))).mul_const z).cexp

theorem exponential_iterate (z : ℂ) (i : ℕ) :
    iteratedDeriv i (exponential z) = fun x => slope z ^ i * exponential z x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    rw [((exponential_deriv z x).const_mul (slope z ^ i)).deriv,pow_succ]
    ring

theorem exponential_norm (z : ℂ) (k i : ℕ) (x : ℝ) :
    dyad k ^ i * ‖iteratedDeriv i (exponential z) x‖ =
      (dyad k * (2*π*‖z‖))^i * Real.exp ((affine x*z).re) := by
  rw [exponential_iterate,norm_mul,norm_pow,slope,norm_mul,norm_mul,
    Complex.norm_of_nonneg (by positivity : 0 ≤ 2*π),Complex.norm_I,mul_one,
    exponential,Complex.norm_exp,mul_pow (dyad k),mul_assoc (dyad k ^ i)]

theorem exponential_scaled (z : ℂ) (k : ℕ) (x : ℝ) :
    ScaledAt k (4096*(1+dyad k*‖z‖)^4 * Real.exp ((affine x*z).re)) (exponential z) x := by
  intro i hi
  rw [exponential_norm]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hd := dyad_pos k
  have hu : dyad k * (2*π*‖z‖) ≤ 8*(1+dyad k*‖z‖) := by
    have hx := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (mul_nonneg hd.le (norm_nonneg z))
    linarith
  refine (pow_le_pow_left₀ (by positivity) hu i).trans ?_
  rw [show (4096:ℝ)*(1+dyad k*‖z‖)^4 = (8*(1+dyad k*‖z‖))^4 by ring]
  exact pow_le_pow_right₀ (by nlinarith [mul_nonneg hd.le (norm_nonneg z)]) hi

lemma phase_abs (β : ℝ) : ‖cexp ((β:ℂ)*I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def phaseRatio (v : ℕ → ℝ) (ℓ : ℕ) (τ : Bool) :=
  cexp ((↑(sign τ * (a*v ℓ)):ℂ)*I)

lemma phaseRatio_norm (v : ℕ → ℝ) (ℓ : ℕ) (τ : Bool) : ‖phaseRatio v ℓ τ‖ = 1 :=
  phase_abs _

lemma phaseRatio_eq (t : SectionSix.Tree) (v : ℕ → ℝ) (i : Node t.n) :
    phaseRatio v i.1 i.2.2 = ((sampling t v).χ i)⁻¹ := by
  change _ = (cexp ((↑(-sign i.2.2 * (a*v i.1)):ℂ)*I))⁻¹
  rw [← Complex.exp_neg,phaseRatio,neg_mul,Complex.ofReal_neg,neg_mul,neg_neg]

namespace SiteFactor
variable (S : Scale)

def prefactor (ℓ : ℕ) (r : ZMod (S.n ℓ)) (m : Sites 5) : ℝ :=
  (S.M ℓ)^2 * Real.exp (-a*S.x ℓ r) / (m.val:ℝ)^2

def residual (s : S.Signs) (J : ℝ) (δ : S.Shift) (ℓ : ℕ) (r : ZMod (S.n ℓ))
    (τ : Bool) (m : Sites 5) : ℂ :=
  S.displacementAt s J δ m - (↑(S.U + S.x ℓ r) - (↑(sign τ * S.v ℓ):ℂ)*I)

lemma residual_re (s : S.Signs) (J : ℝ) (δ : S.Shift) (ℓ : ℕ) (r : ZMod (S.n ℓ))
    (τ : Bool) (m : Sites 5) :
    (residual S s J δ ℓ r τ m).re = (S.displacementAt s J δ m).re - (S.U + S.x ℓ r) := by
  simp [residual]

lemma residual_im (s : S.Signs) (J : ℝ) (δ : S.Shift) (ℓ : ℕ) (r : ZMod (S.n ℓ))
    (τ : Bool) (m : Sites 5) :
    (residual S s J δ ℓ r τ m).im = (S.displacementAt s J δ m).im + sign τ * S.v ℓ := by
  simp [residual]

lemma split_exponential (U y v ε ξ : ℝ) (h : ℂ) :
    ContinuousMellin.twist ξ (U+y) * exponential h ξ =
      (↑(Real.exp (-a*U)):ℂ) * ↑(Real.exp (-a*y)) * ↑(Real.exp (2*π*ε*v*ξ)) *
      cexp ((↑(ε*(a*v)):ℂ)*I) * exponential (h - (↑(U+y) - (↑(ε*v):ℂ)*I)) ξ := by
  unfold ContinuousMellin.twist exponential affine
  simp only [Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  congr 1
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The identity holds for every integer unit, for either branch τ. -/
theorem identity (s : S.Signs) {J : ℝ} (hJ : 0 < J) (δ : S.Shift)
    (i : Node S.n) (τ : Bool) (m : Sites 5) :
    T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i m =
      fun ξ => ((prefactor S i.1 i.2.1 m : ℂ) * phaseRatio S.v i.1 τ) *
        (P S.W S.v i.1 τ ξ * exponential (residual S s J δ i.1 i.2.1 τ m) ξ) := by
  funext ξ
  change (S.n i.1:ℂ) * ContinuousMellin.twist ξ (S.U + S.x i.1 i.2.1) /
      (envelope S.W S.v ξ:ℂ) * (AtomicMellin.siteWeight m *
      cexp (ContinuousMellin.s J (step 5 J) ξ * S.displacementAt s J δ m)) = _
  rw [affine_eq hJ]
  let t := ContinuousMellin.twist ξ (S.U + S.x i.1 i.2.1)
  let z := S.displacementAt s J δ m
  have he : (S.n i.1:ℂ) * t / (envelope S.W S.v ξ:ℂ) * (AtomicMellin.siteWeight m *
      cexp (affine ξ * z)) =
      ((S.n i.1:ℂ) * AtomicMellin.siteWeight m / (envelope S.W S.v ξ:ℂ)) *
        (t * exponential z ξ) := by unfold exponential; ring
  rw [he]
  unfold t z
  rw [split_exponential _ _ (S.v i.1) (sign τ)]
  have hp := S.M_pos i.1
  have hh : (↑(S.M i.1):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  unfold AtomicMellin.siteWeight prefactor phaseRatio P branch residual
  rw [Scale.W,show 2*Real.log 5 = a from rfl]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,
    Complex.ofReal_pow]
  field_simp

end SiteFactor
#print axioms exponential_scaled
#print axioms SiteFactor.identity
end SectionSeven
