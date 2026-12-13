import RieszFactors

/-!
# Density layers with controlled errors

The same interface records the exact values on the prescribed residue
classes, the partial responses on the outer classes, and the uniform error
away from all those classes. The error on a partial response vanishes
when its mixing parameter c equals one.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity RieszDigits SparseSpectrum
open AtomicMellin (Sites rho Units₅)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionSix

variable {ι : Type*}

/-- E bounds the response off all classes. K controls the error on an
outer class and L bounds the negative part of the multiplier. -/
structure Localized (J M : ℝ) (H D : ℕ) (E K L : ℝ)
    (a : ι → Sites 5) (B : ι → ℂ) (f : Layer) : Prop where
  continuous : Continuous f
  real : ∀ u, conj (f u) = f u
  mean : (∫ u, f u ∂omega) = 0
  small : ∀ m : Sites 5, |(m.val:ℝ)| < M/10 → increment J m f = 0
  core : ∀ i m, agree D m (a i) → increment J m f = B i
  outer : ∀ i m, agree (H-1) m (a i) →
    ∃ c : ℝ, -(1/4) ≤ c ∧ -L ≤ c ∧ c ≤ 1 ∧
      ‖increment J m f - (c:ℂ) * B i‖ ≤ (1-c)*K
  other : ∀ m, (∀ i, ¬ agree (H-1) m (a i)) → ‖increment J m f‖ ≤ E

lemma Localized.weaken {J M E K L E' K' L' : ℝ} {H D : ℕ}
    {a : ι → Sites 5} {B : ι → ℂ} {f : Layer}
    (h : Localized J M H D E K L a B f) (he : E ≤ E') (hk : K ≤ K') (hl : L ≤ L') :
    Localized J M H D E' K' L' a B f := by
  refine ⟨h.continuous,h.real,h.mean,h.small,h.core,?_,fun m hm => (h.other m hm).trans he⟩
  intro i m hm
  obtain ⟨c,hc,hc',hu,hr⟩ := h.outer i m hm
  exact ⟨c,hc,le_trans (neg_le_neg hl) hc',hu,
    hr.trans (mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hu))⟩

end SectionSix

namespace RieszDigits.Blocks
variable {ι : Type*} [Fintype ι]
variable {a : ι → Sites 5} {M d J : ℝ} {H e q : ℕ}
variable (b : Blocks (both a) M d H e)

/-- γ=1/8 is the contribution of one product to the deficit bound. -/
def scale (J : ℝ) (H e q : ℕ) := (1/8:ℝ) * mass J H e q

lemma scale_pos (J : ℝ) (H e : ℕ) (hq : 0 < q) : 0 < scale J H e q :=
  mul_pos (by norm_num) (mass_pos J H e hq)

def early (J : ℝ) (q : ℕ) (B : ι × Bool → ℂ) : Layer :=
  b.layer (fun i => B i / scale J H e q) q (1/8)

/-- Quantitative input for a single Riesz product. The sine bound may
be trivial on the first grid, where t=0. -/
structure Factors (a : ι → Sites 5) (B : ι × Bool → ℂ) (z R : ℝ) : Prop where
  pairing : Hermitian B
  norm : ∀ i, ‖B i‖ ≤ R
  size : R ≤ z
  sine : ∃ S t δ : ℝ, sineBound a S ∧ (∀ i, ‖B (i,true) + (t:ℂ)*I‖ ≤ δ) ∧
    2*(|t| * S + (Fintype.card ι:ℝ)*δ) ≤ z

variable {R : ℝ} {B : ι × Bool → ℂ}

theorem early_lower (hq : 0 < q) (h : Factors a B (scale J H e q) R)
    (u : Units₅) : (b.early J q B u).im = 0 ∧ -(1/8) ≤ (b.early J q B u).re := by
  obtain ⟨S,t,δ,hs,hb,hz⟩ := h.sine
  exact b.lower _ (by norm_num : (0:ℝ) ≤ 1/8) u
    (fun _ _ => factor h.pairing hs hb (scale_pos J H e hq) hz _ _)

theorem early_localized (hJ : 0 < J) (hq : 0 < q) (h : Factors a B (scale J H e q) R) :
    Localized J M H (H+(q-1)*e) (R^2/scale J H e q) (R^2/scale J H e q)
      ((1/4) / mass J H e q) (both a) B (b.early J q B) := by
  let z := scale J H e q
  let A := fun i => B i / (z:ℂ)
  have hz : 0 < z := scale_pos J H e hq
  have hA : ∀ i, ‖A i‖ ≤ R/z := by
    intro i
    rw [show A i = B i / (z:ℂ) from rfl,norm_div,Complex.norm_of_nonneg hz.le]
    exact div_le_div_of_nonneg_right (h.norm i) hz.le
  have hr := (div_le_one hz).mpr h.size
  have he : (1/8:ℝ) * mass J H e q * (R/z)^2 = R^2/z := by
    change z * (R/z)^2 = _
    field_simp
  have hc : ∀ i, (↑((1/8:ℝ) * mass J H e q):ℂ) * A i = B i :=
    fun i => mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')
  refine ⟨b.layer_continuous _ _ _,?_,b.layer_mean _ _ _,?_,?_,?_,?_⟩
  · intro u
    apply Complex.ext
    · simp
    simp [(b.early_lower hq h u).1]
  · exact fun m hm => b.layer_small hJ m _ _ _ hm
  · intro i m hm
    exact (b.layer_core hJ m _ _ i hm).trans (hc _)
  · intro i m hm
    obtain ⟨hl,hu⟩ := average_bounds J H e hq m (both a i)
    have hc' := average_lower hJ H b.width hq m (both a i)
    rw [neg_div] at hc'
    refine ⟨_,hl,hc',hu,?_⟩
    have ht := b.layer_partial hJ m hq (by norm_num : (0:ℝ) ≤ 1/8) i hA hr hm
    rw [hc,he] at ht
    exact ht
  intro m hm
  exact (b.layer_other hJ m q (by norm_num : (0:ℝ)≤1/8) hA hr hm).trans_eq he

theorem early_continuous_coeff {X : Type*} [TopologicalSpace X] {B : X → ι × Bool → ℂ}
    (hJ : 0 < J) (q : ℕ) (m : Sites 5) (hc : ∀ i, Continuous (fun x => B x i)) :
    Continuous (fun x => increment J m (b.early J q (B x))) :=
  b.layer_continuous_coeff hJ m q _ (fun i => (hc i).div_const _)

#print axioms early_lower
#print axioms early_localized
#print axioms early_continuous_coeff
end RieszDigits.Blocks
