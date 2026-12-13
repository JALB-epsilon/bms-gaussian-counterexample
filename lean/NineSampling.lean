import NineLevels

/-!
# Principal terms and shifted copies

At the main site the signed sampling phase cancels the signed multiplier.
The resulting inverse samples reconstruct the periodization of the input.
Its shifted copies have a common cutoff supported far from the origin.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open AtomicMellin (Sites Units₅ step step_pos padicZ reflect rho)
open ContinuousMellin (Site Samples)
open Metric
open scoped AtomicMellin
open AtomicMellin (siteWeight displacement base_five_bound padicZ_lower_bound)
open ContinuousMellin (attenuation offset cellWeight relError s twist Q siteSymbol frequencySum)

open SectionSix (Tree)
open SectionFive (Scale)
open SectionSeven (Cost X Dominant SiteBounds Exterior T P sampling main adjusted envelope levelWeight)
open MellinSampling (grid inverse phase)
open Lattice (node observe group)

namespace Layout
variable (A : Layout) {u v : Profile} {D : ℝ}

def input (ℓ : ℕ) (u : Profile) := part (levelCut A.t.n) ℓ u

def coefficient (ℓ : ℕ) (u M : Profile) (p : ℤ × Fin (A.t.n ℓ)) (ξ : ℝ) :=
  M ξ * inverse (A.input ℓ u) (grid p)

def synthesis (ℓ : ℕ) (u M : Profile) :=
  total (fun p : ℤ × Fin (A.t.n ℓ) => wave p (A.coefficient ℓ u M p))

theorem input_cont (ℓ : ℕ) (hu : Continuous u) : Continuous (A.input ℓ u) :=
  (A.scheme.cut_cont ℓ).mul hu

theorem input_band (ℓ : ℕ) (u : Profile) : MellinSampling.InBand (A.t.n ℓ) (A.input ℓ u) := by
  intro x hx
  simp only [input,part,Pi.mul_apply,cutoff,levelCut_high A.t.n A.t.pos hx.le,
    Complex.ofReal_zero,zero_mul]

theorem input_bound (ℓ : ℕ) (hu : Bound partition u D) (p : ℤ × Fin (A.t.n ℓ)) :
    ‖inverse (A.input ℓ u) (grid p)‖ ≤
      samplingConstant*A.H ℓ*D/(1+|(p.1:ℝ)|)^2 := by
  have hh : ‖A.scheme.sample u p.1 (node A.t ℓ true p.2)‖ ≤
      samplingConstant*A.H ℓ*D/(1+|(p.1:ℝ)|)^2 :=
    A.system.estimates.bound hu p.1 (node A.t ℓ true p.2)
  rw [A.scheme.sample_norm,A.point] at hh
  exact hh

theorem coefficient_cont (ℓ : ℕ) (u : Profile) {M : Profile}
    (hM : Continuous M) (p : ℤ × Fin (A.t.n ℓ)) : Continuous (A.coefficient ℓ u M p) :=
  hM.mul_const _

theorem synthesis_normal (ℓ : ℕ) (hu : Bound partition u D) {M : Profile}
    (hM : Continuous M) :
    Normal (fun p : ℤ × Fin (A.t.n ℓ) => wave p (A.coefficient ℓ u M p)) := by
  refine ⟨fun p => (continuous_const.mul (cont_twist (grid p))).mul
    (A.coefficient_cont _ _ hM p),fun a b => ?_⟩
  obtain ⟨K,hk,hM'⟩ := compact_bound hM a b
  refine ⟨_,(MellinSampling.summable_grid_majorant (A.t.n ℓ)
    (samplingConstant*A.H ℓ*D)).mul_left (‖(A.t.n ℓ:ℂ)⁻¹‖ * K),?_⟩
  intro p ξ hx
  simp only [wave,modulate,coefficient,norm_mul,MellinSampling.norm_phase,
    mul_one,←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hM' _ hx) (norm_nonneg _))
    (A.input_bound ℓ hu p) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hk)

theorem synthesis_apply (ℓ : ℕ) (hu : Bound partition u D) (M : Profile) (ξ : ℝ) :
    A.synthesis ℓ u M ξ = M ξ * ∑' j : ℤ, A.input ℓ u (ξ+j*A.t.n ℓ) := by
  have hs := MellinSampling.summable_of_sample_bound (A.input_bound ℓ hu)
  rw [← MellinSampling.sampling (A.input_cont ℓ hu.cont) (A.input_band ℓ u).compact hs ξ,
    ←tsum_mul_left,←tsum_mul_left]
  unfold synthesis total
  apply tsum_congr
  intro p
  unfold wave modulate coefficient
  ring

/-- The operator for the nonzero shifts uses the shifted principal symbol. -/
theorem sampling_split (ℓ : ℕ) (hu : Bound partition u D) (M : Profile) :
    M*u - A.synthesis ℓ u M =
      (M * (1 - cutoff (levelCut A.t.n) ℓ)) * u -
      A.synthesis ℓ u (M * shiftCut A.t.n ℓ) := by
  funext ξ
  have hb := A.input_band ℓ u
  have ht := (summable_of_finite_support
    (MellinSampling.finite_shifts (n:=A.t.n ℓ) hb.compact ξ)).tsum_eq_add_tsum_ite 0
  have hs : (∑' j : ℤ, A.input ℓ u (ξ+j*A.t.n ℓ)) =
      A.input ℓ u ξ + MellinSampling.aliases (A.t.n ℓ) (A.input ℓ u) ξ := by
    simpa only [Int.cast_zero, zero_mul, add_zero, MellinSampling.aliases] using ht
  rw [MellinSampling.aliases_eq_cutoff hb (shiftCut A.t.n ℓ)
    (fun _ hx => shiftCut_zero A.t.n A.t.pos hx)
    (fun _ hx => shiftCut_one A.t.n A.t.pos hx)] at hs
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.one_apply,A.synthesis_apply ℓ hu]
  change (∑' j : ℤ, A.input ℓ u (ξ+j*A.t.n ℓ)) =
    cutoff (levelCut A.t.n) ℓ ξ * u ξ + _ at hs
  linear_combination -M ξ * hs

theorem principal_cancel (ℓ : ℕ) (τ : Bool) (p : ℤ × Fin (A.t.n ℓ)) (u : Profile) :
    (fun ξ => main A.W A.v A.scheme (node A.t ℓ τ p.2) ξ *
      A.scheme.sample u p.1 (node A.t ℓ τ p.2)) =
    A.coefficient ℓ u (P A.W A.v ℓ τ) p := by
  let i := node A.t ℓ τ p.2
  have hn : A.scheme.χ i ≠ 0 := norm_ne_zero_iff.mp ((A.scheme.χ_unit i).trans_ne one_ne_zero)
  funext ξ
  rw [Scheme.sample,A.point]
  change (A.scheme.χ i)⁻¹ * P A.W A.v ℓ τ ξ *
    (A.scheme.χ i * inverse (A.input ℓ u) (grid p)) = _
  rw [coefficient]
  field_simp


/-- For a multiplier with symbol bound M₀, the estimate uses the
lattice factor 1+K/n and the sample weight of the same level. -/
theorem synthesis_bound {ℓ k : ℕ} (hu : Bound partition u D) {M : Profile}
    {M₀ : ℝ} (hM : Symbol k M₀ M) (y : ℝ) :
    (1+|y|)^2 * ‖probe partition (A.synthesis ℓ u M) k y‖ ≤
      8192*bandConstant*(M₀*(samplingConstant*A.H ℓ*D))*(1+X A.t.n k ℓ) := by
  have hs := A.synthesis_normal ℓ hu hM.smooth.continuous
  unfold synthesis
  rw [←(hs.probe_sum partition_bands k y).tsum_eq]
  have := hM.nonneg
  have := hu.nonneg
  have := A.Hpos ℓ
  have := samplingConstant_nonneg
  apply grid_wave partition_bands (by positivity)
  intro p
  apply (hM.mul_const (inverse (A.input ℓ u) (grid p))).mono
  rw [mul_div_assoc M₀]
  exact mul_le_mul_of_nonneg_left (A.input_bound _ hu p) hM.nonneg

def linearTerms (u : Profile) := A.system.series (A.system.linearPart u)

def discrepancy (u : Profile) (ℓ : ℕ) (τ : Bool) (p : ℤ × Fin (A.t.n ℓ)) (m : Site) (ξ : ℝ) :=
  adjusted A.t A.η A.J A.U A.W A.v (node A.t ℓ τ p.2) m ξ * A.scheme.lift u p.1 m

theorem linear_wave (u : Profile) (ℓ : ℕ) (τ : Bool) (p : ℤ × Fin (A.t.n ℓ)) (m : Site) :
    A.linearTerms u (p.1,m) =
      wave p (A.discrepancy u ℓ τ p m + Lattice.atAnchor A.t (node A.t ℓ τ p.2) m
        (A.coefficient ℓ u (P A.W A.v ℓ τ) p)) := by
  let i := node A.t ℓ τ p.2
  unfold linearTerms
  rw [A.wave_series _ ℓ τ p]
  congr 1
  by_cases hm : m = A.t.grid.anchor i
  · subst m
    rw [←A.principal_cancel]
    funext ξ
    change T A.η A.J A.U A.B A.scheme i (A.t.grid.anchor i) ξ *
      A.scheme.lift u p.1 (A.t.grid.anchor i) = _
    rw [Pi.add_apply,Lattice.atAnchor,if_pos rfl,discrepancy,adjusted,if_pos rfl,
      Pi.sub_apply,sub_mul]
    erw [A.scheme.lift_anchor,sub_add_cancel]
    rfl
  · funext ξ
    rw [Pi.add_apply,Lattice.atAnchor,if_neg hm,discrepancy,adjusted,if_neg hm,
      Pi.zero_apply,add_zero]
    rfl

theorem discrepancy_bound {ℓ k : ℕ} (hu : Bound partition u D) (τ : Bool) (y : ℝ) :
    (1+|y|)^2 * ‖group A.t (observe partition k y (A.linearTerms u)) ℓ τ -
      probe partition (A.synthesis ℓ u (P A.W A.v ℓ τ)) k y‖ ≤
        8192*bandConstant*((2*A.C/A.N^14*A.E k ℓ)*(samplingConstant*A.H ℓ*D))*
          (1+X A.t.n k ℓ) := by
  have hd := hu.nonneg
  have hc := A.nonneg
  have he := A.levels.nonneg k ℓ
  have hs := samplingConstant_nonneg
  have hh := A.Hpos ℓ
  apply Lattice.group_delta A.t partition_bands (System.normal_linear A.cont hu)
    (A.synthesis_normal ℓ hu (A.principal_cont ℓ τ))
    (A.coefficient_cont _ _ (A.principal_cont ℓ τ)) (by positivity)
  intro p
  refine ⟨A.discrepancy u ℓ τ p,?_,fun m _ => A.linear_wave u ℓ τ p m⟩
  rw [mul_div_assoc]
  exact (A.sites.error k (node A.t ℓ τ p.2)).mul_const
    (fun m => A.scheme.lift u p.1 m) (by positivity)
    (fun m hm => A.class_bound hu p.1 _ hm)

end Layout

#print axioms Layout.sampling_split
#print axioms Layout.discrepancy_bound
end
end SectionNine
