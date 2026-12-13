import ExteriorDerivatives

/-!
# The real-frequency exterior contribution

At most eight powers of K come from the product of the two factors.
The exponential estimate supplies thirteen powers of decay. Summing
the surviving K^(-5) bound over the inverse-square weights gives
the exact hypothesis of the real-frequency argument.
-/
open Set Real Complex Filter MeasureTheory
open SectionNine UnitDensity
open SectionFive (Scale)
open AtomicMellin (Sites rho Units₅ step padicZ displacement siteWeight)
open scoped AtomicMellin Topology ComplexConjugate ContDiff
noncomputable section
namespace SectionSeven

namespace ExteriorRate
variable {S : Scale} {s : S.Signs} {J : ℝ} {δ : S.Shift}

def productFactor := 16 * 17^5 * 8^4 * 4096 * 5^4 * magnitude

lemma productFactor_pos : 0 < productFactor := by
  have := magnitude_pos
  unfold productFactor
  positivity

theorem scaled_estimate (h : S.DensityInputs J δ) {z : ℂ} (hz : ‖z‖ ≤ 3)
    {k : ℕ} {x : ℝ} (hx : x ∈ Window k) :
    ScaledAt k (productFactor * S.N / dyad k^5) (invProfile S * carrier S.U z) x := by
  refine ((inv_scaled h.schedule k x).mul (carrier_scaled h.schedule hz k x)
    (invProfile_smooth S) (carrier_smooth _ _)).mono ?_
  have hd := dyad_pos k
  have hs := size_pos S
  have hm := magnitude_pos
  have he : invEnv S x * Real.exp ((affine x*z).re) ≤ magnitude * (1/dyad k^13) := by
    rw [invEnv,one_div,inv_mul_eq_div]
    exact (relative_bound S hz x).trans (mul_le_mul_of_nonneg_left (band_decay h hx) hm.le)
  let C := (16 * 17^5 * 8^4 * 4096 * 5^4 : ℝ)
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ = (C * dyad k^8 * size S^8) * (invEnv S x * Real.exp ((affine x*z).re)) := by
      unfold C
      ring
    _ ≤ (C * dyad k^8 * S.N) * (magnitude * (1/dyad k^13)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (size_power S) (by positivity)) he
        (mul_nonneg (one_div_nonneg.mpr (S.envelope_pos x).le) (Real.exp_pos _).le) (by positivity)
    _ = _ := by
      unfold C productFactor
      field_simp

theorem symbol (h : S.DensityInputs J δ) (hs : S.Balanced s)
    {m : Sites 5} (hm : owner (S.tree s) m = none) (k : ℕ) :
    Symbol k (w m * (productFactor * S.N / dyad k^5))
      (outside (S.eta s J δ) J S.U (envelope S.W S.v) m) := by
  let z := S.displacementAt s J δ m
  have hz : ‖z‖ ≤ 3 := h.exterior hs ((owner_none _ _).mp hm)
  have he : outside (S.eta s J δ) J S.U (envelope S.W S.v) m =
      fun x => siteWeight m * (invProfile S * carrier S.U z) x := by
    funext x
    change ContinuousMellin.twist x S.U / (envelope S.W S.v x:ℂ) *
      (siteWeight m * cexp (ContinuousMellin.s J (step 5 J) x * z)) = _
    rw [affine_eq h.J_pos, Pi.mul_apply,invProfile,invEnv,Complex.ofReal_div,Complex.ofReal_one,
      carrier,exponential]
    ring
  have hh : Symbol k (productFactor * S.N / dyad k^5) (invProfile S * carrier S.U z) :=
    ⟨(invProfile_smooth _).mul (carrier_smooth _ _),fun _ hx => scaled_estimate h hz hx⟩
  rw [he,← w_norm]
  exact hh.const_mul _

end ExteriorRate

open ExteriorRate
def exteriorFactor := 30 * productFactor

lemma exteriorFactor_pos : 0 < exteriorFactor := mul_pos (by norm_num) productFactor_pos

theorem exterior_estimate {S : Scale} {s : S.Signs} {J : ℝ} {δ : S.Shift}
    (h : S.DensityInputs J δ) (hs : S.Balanced s) :
    Exterior (S.tree s) (S.eta s J δ) J S.U (S.N:ℝ) (envelope S.W S.v) exteriorFactor := by
  intro k
  let R := productFactor * S.N / dyad k^5
  have hp : 0 ≤ R := div_nonneg (mul_nonneg productFactor_pos.le (by positivity))
    (pow_nonneg (dyad_pos _).le _)
  refine ⟨fun m => w m * R, fun m => mul_nonneg (w_nonneg m) hp,
    w_sum.1.mul_right R,?_,fun m hm => symbol h hs hm k⟩
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right w_sum.2 hp).trans_eq (by unfold R exteriorFactor; ring)

#print axioms ExteriorRate.symbol
#print axioms exterior_estimate
end SectionSeven
