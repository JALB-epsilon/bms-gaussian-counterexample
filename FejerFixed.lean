import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Brouwer
import FejerBands

/-!
# Passing from finite systems to all integer harmonics

Equip the space of complex sequences with the product topology. Each Fejér
projection has finite rank. For a compact convex set preserved by the
projections, Brouwer gives a solution of the projected equation. Along a
convergent subsequence each individual Fejér weight tends to one. The limit
therefore solves the equation at every integer, including zero.

The argument only requires continuity on the compact set. In particular
it does not assume that the nonlinear map is a contraction.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace IntegerBands
open Filter Set
open scoped Topology

/-- Keep the coefficients of the Fejér mean in the finite window `[-h,h]`. -/
def truncate (h : ℕ) : Seq →ₗ[ℝ] (↥(Finset.Icc (-(h:ℤ)) (h:ℤ)) → ℂ) where
  toFun u k := project h u k
  map_add' u v := by ext k : 1; simp [project, mul_add]
  map_smul' a u := by
    ext k : 1
    simp [project, Complex.real_smul, mul_left_comm]

/-- Extend the finite window by zero. -/
def extend (h : ℕ) (v : ↥(Finset.Icc (-(h:ℤ)) (h:ℤ)) → ℂ) (k : ℤ) : ℂ :=
  if hk : k ∈ Finset.Icc (-(h:ℤ)) (h:ℤ) then v ⟨k,hk⟩ else 0

lemma extend_truncate (h : ℕ) (u : Seq) : extend h (truncate h u) = project h u := by
  funext k
  unfold extend
  split
  · rfl
  · next hk =>
    rw [Finset.mem_Icc] at hk
    have hz : h - k.natAbs = 0 := by omega
    simp [project, fejer, hz]

lemma continuous_truncate (h : ℕ) : Continuous (truncate h) := by
  apply continuous_pi
  intro k
  exact continuous_const.mul (continuous_apply k.val)

lemma continuous_extend (h : ℕ) : Continuous (extend h) := by
  apply continuous_pi
  intro k
  by_cases hk : k ∈ Finset.Icc (-(h:ℤ)) (h:ℤ)
  · simp only [extend, dif_pos hk]
    exact continuous_apply _
  · simp only [extend, dif_neg hk]
    exact continuous_const

/-- The projected equation is a genuine finite-dimensional fixed-point problem. -/
theorem projected_fixed {K : Set Seq} (hc : Convex ℝ K) (hk : IsCompact K)
    (hne : K.Nonempty) (T : Seq → Seq) (hT : ContinuousOn T K)
    (hm : MapsTo T K K) (h : ℕ) (hp : MapsTo (project h) K K) :
    ∃ u ∈ K, project h (T u) = u := by
  let s := (truncate h) '' K
  have he : MapsTo (extend h) s K := by
    rintro _ ⟨u, hu, rfl⟩
    rw [extend_truncate]
    exact hp hu
  let t := truncate h ∘ T ∘ extend h
  have ht : MapsTo t s s := fun v hv => ⟨_, hm (he hv), rfl⟩
  have htc : ContinuousOn t s :=
    (continuous_truncate h).comp_continuousOn
      (hT.comp (continuous_extend h).continuousOn he)
  let f : C(s, s) := ⟨ht.restrict t s s, htc.mapsToRestrict ht⟩
  obtain ⟨v,hv⟩ := IndependentBrouwer.brouwer_fixed_point s
    (hc.linear_image (truncate h)) (hk.image (continuous_truncate h))
    (hne.image (truncate h)) f
  have heq : truncate h (T (extend h v.val)) = v.val := congrArg Subtype.val hv
  exact ⟨extend h v.val, he v.property,
    (extend_truncate _ _).symm.trans (congrArg (extend h) heq)⟩

/-- A single sequence solves all coordinates of a continuous self-map.
The supplied Fejér stability is checked separately for each band. -/
theorem fejer_fixed {K : Set Seq} (hc : Convex ℝ K) (hk : IsCompact K)
    (hne : K.Nonempty) (hp : ∀ h : ℕ, 0 < h → MapsTo (project h) K K)
    (T : Seq → Seq) (hT : ContinuousOn T K) (hm : MapsTo T K K) :
    ∃ u ∈ K, T u = u := by
  choose u hu heq using fun h : ℕ =>
    projected_fixed hc hk hne T hT hm (h+1) (hp _ (Nat.succ_pos _))
  obtain ⟨v, hv, φ, hφ, hvφ⟩ := hk.tendsto_subseq hu
  have hTv : Tendsto (T ∘ u ∘ φ) atTop (𝓝 (T v)) :=
    (hT v hv).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hvφ, Eventually.of_forall fun i => hu (φ i)⟩)
  refine ⟨v,hv,?_⟩
  apply tendsto_nhds_unique _ hvφ
  rw [tendsto_pi_nhds] at hTv ⊢
  intro k
  have hw := (project_tendsto k).comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp hw).mul (hTv k)
  change Tendsto (fun i => project (φ i+1) (T (u (φ i))) k) atTop
    (𝓝 (((1:ℝ):ℂ) * T v k)) at hh
  simpa only [heq, Complex.ofReal_one, one_mul, Function.comp_apply] using hh

#print axioms fejer_fixed

end IntegerBands

