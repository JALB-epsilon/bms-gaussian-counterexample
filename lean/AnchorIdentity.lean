import SiteSymbolIdentity

/-!
# Rounding error and the exact site identity

At a prescribed grid point the residual in the general factorization
is exactly the displacement or its conjugate. Rounding the integer site
perturbs its mass by at most ten times the relative rounding error.
-/
open Set Real Complex Filter MeasureTheory
open SectionNine UnitDensity
open SectionFive (Scale)
open AtomicMellin (Sites rho Units₅ step padicZ displacement)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionSeven.SiteFactor

lemma inverse_square_error {y ε : ℝ} (hh : |y-1| ≤ ε) (he : ε ≤ 1/2) :
    |1/y^2-1| ≤ 10*ε := by
  have hb := abs_le.mp hh
  have hp : 0 < y := by linarith
  have hs : 1/4 ≤ y^2 := by nlinarith
  have hu : |y+1| ≤ 5/2 := by rw [abs_of_pos (by linarith)]; linarith
  have hε := (abs_nonneg _).trans hh
  rw [show 1/y^2 - 1 = -((y-1)*(y+1))/y^2 by field_simp; ring,
    abs_div,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < y^2)]
  rw [div_le_iff₀ (by positivity : 0 < y^2)]
  exact (mul_le_mul hh hu (abs_nonneg _) hε).trans
    (by nlinarith [mul_le_mul_of_nonneg_left hs hε])

variable (S : Scale)

def rounding (s : S.Signs) (i : Node S.n) :=
  prefactor S i.1 i.2.1 ((S.tree s).grid.anchor i) - 1

lemma target_sq (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    (S.target ℓ i)^2 = S.M ℓ^2 * Real.exp (-a*S.x ℓ i) := by
  rw [Scale.target,mul_pow,Scale.frac,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<5),
    ← Real.exp_nat_mul,a]
  push_cast
  ring_nf

lemma anchor_absolute (s : S.Signs) (i : Node S.n) :
    |(((S.tree s).grid.anchor i).val:ℝ)| = |(((S.tree s).site i.1 i.2.1).val:ℝ)| := by
  change |((SectionSix.signed ((S.tree s).site _ _) i.2.2).val:ℝ)| = _
  cases i.2.2 <;> simp [SectionSix.signed,AtomicMellin.reflect]

theorem rounding_bound (s : S.Signs) (i : Node S.n) :
    |rounding S s i| ≤ 10/(S.N:ℝ)^300 := by
  have hn : 2 ≤ (S.N:ℝ)^300 := by
    have hs := S.real_large
    exact le_trans (by linarith : 2 ≤ (S.N:ℝ)) (le_self_pow₀ (by linarith) (by decide))
  have he := inverse_square_error (S.tree_relative s i.1 i.2.1)
    (one_div_le_one_div_of_le (by norm_num) hn)
  rw [← anchor_absolute S s i,div_pow,sq_abs,target_sq,div_div_eq_mul_div,one_mul,
    ← mul_div_assoc,mul_one] at he
  exact he

theorem anchor_residual {s : S.Signs} {J : ℝ} {δ : S.Shift} (h : S.DensityInputs J δ)
    (hs : S.Balanced s) (i : Node S.n) :
    residual S s J δ i.1 i.2.1 i.2.2 ((S.tree s).grid.anchor i) =
    SectionSix.paired (δ i.1 i.2.1) i.2.2 := by
  have he : S.displacementAt s J δ ((S.tree s).grid.anchor i) =
      SectionSix.paired (S.prescribed S.U S.v δ i.1 i.2.1) i.2.2 :=
    (h.realization hs).displacement_at i.1 i.2
  rw [residual,he,Scale.prescribed]
  cases i.2.2 <;> simp [SectionSix.paired,sign]

theorem anchor_identity {s : S.Signs} {J : ℝ} {δ : S.Shift} (h : S.DensityInputs J δ)
    (hs : S.Balanced s) (i : Node S.n) :
    T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i
      ((S.tree s).grid.anchor i) =
    fun ξ => ((↑(1+rounding S s i):ℂ) * phaseRatio S.v i.1 i.2.2) *
      (P S.W S.v i.1 i.2.2 ξ * exponential (SectionSix.paired (δ i.1 i.2.1) i.2.2) ξ) := by
  rw [identity S s h.J_pos δ i i.2.2,anchor_residual S h hs]
  simp [rounding]

#print axioms rounding_bound
#print axioms anchor_identity
end SectionSeven.SiteFactor
