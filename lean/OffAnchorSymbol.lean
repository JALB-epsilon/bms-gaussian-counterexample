import OffAnchorDecay

/-!
# Pointwise bounds for the representatives of a last class

The exact site factorization is valid for either branch. Smoothness
uses any one branch on the whole line. For the derivative at a fixed
frequency the sign is fixed before applying the product rule.
-/

open Set Filter Real
open SectionSeven SectionSeven.SiteFactor SectionNine
open AtomicMellin (Sites)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable {S : Scale} {J : ℝ} {δ : S.Shift} {s : S.Signs}
variable {ℓ k : ℕ} {m : Sites 5} {i : (S.tree s).Label ℓ} {ξ : ℝ}
variable (h : S.DensityInputs J δ) (hs : S.Balanced s)


def offWeight (S : Scale) (ℓ : ℕ) (m : Sites 5) :=
  S.M ℓ ^ 2 * S.surcharge ℓ m * (1 / (m.val:ℝ)^2)

lemma offWeight_nonneg (S : Scale) (ℓ : ℕ) (m : Sites 5) : 0 ≤ S.offWeight ℓ m :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (S.surcharge_pos ℓ m).le) (by positivity)

lemma bound_prefactor (S : Scale) (ℓ : ℕ) (r : ZMod (S.n ℓ)) (m : Sites 5) (τ : Bool) :
    ‖(prefactor S ℓ r m:ℂ) * phaseRatio S.v ℓ τ‖ ≤
      S.M ℓ ^ 2 * (1 / (m.val:ℝ)^2) := by
  have hx := S.x_nonneg ℓ r
  have ha : 0 < a := by unfold a; linarith [log_five_lower]
  have hp : 0 ≤ prefactor S ℓ r m := by unfold prefactor; positivity
  rw [norm_mul,phaseRatio_norm,mul_one,Complex.norm_of_nonneg hp,prefactor,mul_one_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_of_le_one_right (sq_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx))

private lemma scaled_const {D : ℝ} {f : Profile} {x : ℝ}
    (hf : ContDiff ℝ 4 f) (hb : ScaledAt k D f x) (c : ℂ) :
    ScaledAt k (‖c‖ * D) (fun y => c*f y) x := by
  intro i hi
  erw [iteratedDeriv_const_mul c (hf.contDiffAt.of_le (small_order hi)),
    norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb i hi) (norm_nonneg _)

include h in
lemma off_smooth (i : Node S.n) (m : Sites 5) :
    ContDiff ℝ 4 (T (S.eta s J δ) J S.U (envelope S.W S.v)
      (sampling (S.tree s) S.v) i m) := by
  rw [SiteFactor.identity S s h.J_pos δ i true m]
  exact contDiff_const.mul ((S.P_smooth _ _).mul (exponential_smooth _))

include h hs in
theorem off_symbol (k : ℕ) (i : Node S.n) (m : Sites 5)
    (hm : (S.tree s).Last i.1 i.2 m) :
    Symbol k (residualFactor*(S.N:ℝ)^13*S.E k i.1*S.offWeight i.1 m)
      (T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i m) := by
  refine ⟨off_smooth h i m, fun ξ hξ => ?_⟩
  rw [SiteFactor.identity S s h.J_pos δ i (orientation ξ) m]
  have hh := residual_product_scaled h hs hm hξ
  have hf := (S.P_smooth i.1 (orientation ξ)).mul
    (exponential_smooth (S.offResidual s J δ i.1 i.2 m ξ))
  apply (scaled_const hf hh _).mono
  have hc := residualFactor_pos
  have hx := S.X_pos k i.1
  have he := S.E_pos k i.1
  have hs' := S.surcharge_pos i.1 m
  have hd := div_le_self he.le (by linarith : 1 ≤ 1+X S.n k i.1)
  have hq := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ residualFactor * (S.N:ℝ)^13))
    hs'.le
  exact (mul_le_mul (S.bound_prefactor i.1 i.2.1 m (orientation ξ)) hq
    hh.nonneg (by positivity)).trans_eq (by unfold offWeight; ring)

end SectionFive.Scale
