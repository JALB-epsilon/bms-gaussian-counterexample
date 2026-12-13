import NineLayout

/-!
# Summing levels within a frequency band

The weight K⁴(1+|y|)² is applied before summing the signed levels.
The same majorant works for all bands and all spatial points.
The principal multipliers add to the identity under the band integral.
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

def charge (k : ℕ) (y : ℝ) (b : ℂ) := dyad k^4 * (1+|y|)^2 * ‖b‖

theorem charge_le {k : ℕ} {y c : ℝ} {b : ℂ} :
    charge k y b ≤ c ↔ ‖b‖ ≤ c/(dyad k^4 * (1+|y|)^2) := by
  have := dyad_pos k
  rw [le_div_iff₀ (by positivity),mul_comm ‖b‖,charge]

theorem charge_add (k : ℕ) (y : ℝ) (b c : ℂ) :
    charge k y (b+c) ≤ charge k y b + charge k y c := by
  unfold charge
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

theorem charge_sub (k : ℕ) (y : ℝ) (b c : ℂ) :
    charge k y (b-c) ≤ charge k y b + charge k y c := by
  unfold charge
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)

theorem charge_symm (k : ℕ) (y : ℝ) (b c : ℂ) :
    charge k y (b-c) = charge k y (c-b) := by rw [charge,charge,norm_sub_rev]

theorem charge_grid {k : ℕ} {y D : ℝ} {b : ℂ} (h : (1+|y|)^2 * ‖b‖ ≤ D) :
    charge k y b ≤ dyad k^4 * D := by
  rw [charge,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem charge_normal {ψ : Family} {u : Profile} {D : ℝ} (hp : 0 ≤ D)
    (hc : Continuous u) (h : ∀ k y, charge k y (probe ψ u k y) ≤ D) :
    Bound ψ u D :=
  ⟨hp,hc,fun k y => charge_le.mp (h k y)⟩

theorem probe_sub {ψ : Family} {C : ℝ} {u v : Profile}
    (hp : Bands ψ C) (hu : Continuous u) (hv : Continuous v) (k : ℕ) (y : ℝ) :
    probe ψ (u-v) k y = probe ψ u k y - probe ψ v k y := by
  rw [sub_eq_add_neg,hp.probe_add hu (show Continuous (-v) from hv.neg),probe_neg,sub_eq_add_neg]

namespace Layout
variable (A : Layout)

theorem wt_nonneg (k ℓ : ℕ) : 0 ≤ A.wt k ℓ :=
  mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (A.levels.nonneg _ _)

theorem wt_ge (k ℓ : ℕ) : A.E k ℓ ≤ A.wt k ℓ := by
  have hx := A.Xpos k ℓ
  exact le_mul_of_one_le_left (A.levels.nonneg k ℓ)
    (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right hx.le)) (Real.one_le_exp hx.le))

theorem E_summable (k : ℕ) : Summable (A.E k) :=
  (A.levels.summable k).of_nonneg_of_le (A.levels.nonneg k) (A.wt_ge k)

theorem level_sum {k : ℕ} {y D : ℝ} {F : ℕ → Bool → ℂ} {b : ℂ}
    (hD : 0 ≤ D) (hs : HasSum (fun ℓ => ∑ τ : Bool, F ℓ τ) b)
    (h : ∀ ℓ τ, charge k y (F ℓ τ) ≤ D * A.wt k ℓ) :
    charge k y b ≤ 2 * D * A.C := by
  have hk := dyad_pos k
  apply charge_le.mpr
  have hw := (((A.levels.summable k).hasSum.mul_left (2*D)).div_const
    (dyad k^4 * (1+|y|)^2))
  apply (hs.norm_le_of_bounded hw _).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (A.levels.budget k) (by positivity)) (by positivity))
  intro ℓ
  rw [Fintype.sum_bool]
  apply (norm_add_le _ _).trans
  exact (add_le_add (charge_le.mp (h ℓ true)) (charge_le.mp (h ℓ false))).trans
    (le_of_eq (by
      change _ = 2*D*A.wt k ℓ/(dyad k^4*(1+|y|)^2)
      ring))

theorem principal_cont (ℓ : ℕ) (τ : Bool) : Continuous (P A.W A.v ℓ τ) :=
  (A.levels.principal 0 ℓ τ).smooth.continuous

theorem principal_majorant (k : ℕ) (τ : Bool) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ ℓ (ξ : ℝ), |ξ| ≤ 2 * dyad k →
      ‖P A.W A.v ℓ τ ξ‖ ≤ d ℓ := by
  induction k with
  | zero =>
    exact ⟨_, (A.E_summable 0).mul_left (A.C * A.N^5), fun ℓ ξ hx =>
      (A.levels.principal 0 ℓ τ).value ⟨hx,Or.inl rfl⟩⟩
  | succ k ih =>
    obtain ⟨d,hd,hb⟩ := ih
    refine ⟨_,hd.add ((A.E_summable (k+1)).mul_left (A.C*A.N^5)),?_⟩
    intro ℓ ξ hx
    by_cases ht : |ξ| ≤ 2 * dyad k
    · exact (hb _ _ ht).trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg A.nonneg (pow_nonneg A.positive.le _))
          (A.levels.nonneg _ _)))
    · have he : dyad (k+1) / 2 ≤ |ξ| := by
        unfold dyad at *
        rw [pow_succ]
        linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k]
      have hd0 := (norm_nonneg _).trans (hb ℓ 0 (by simp [dyad_pos k |>.le]))
      exact ((A.levels.principal (k+1) ℓ τ).value ⟨hx,Or.inr he⟩).trans
        (le_add_of_nonneg_left hd0)

theorem principal_normal (τ : Bool) {u : Profile} (hu : Continuous u) :
    Normal (fun ℓ => P A.W A.v ℓ τ * u) := by
  refine ⟨fun ℓ => (A.principal_cont ℓ τ).mul hu,fun a b => ?_⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (|a|+|b|) (by norm_num : (1:ℝ)<2)
  obtain ⟨d,hd,hb⟩ := A.principal_majorant k τ
  obtain ⟨M,_,hh⟩ := compact_bound hu a b
  refine ⟨_,hd.mul_right M,fun ℓ ξ hx => ?_⟩
  rw [Pi.mul_apply,norm_mul]
  have he : |ξ| ≤ 2 * dyad k := by
    unfold dyad
    have := hx.1
    have := hx.2
    rw [abs_le]
    constructor <;> linarith [neg_le_abs a,le_abs_self b,abs_nonneg a,abs_nonneg b]
  have hm := hb ℓ ξ he
  exact mul_le_mul hm (hh _ hx) (norm_nonneg _) ((norm_nonneg _).trans hm)


/-- The zero-shift principal multipliers add to the identity, including
under the inverse integral of each band. -/
theorem principal_sum {u : Profile} (hu : Continuous u) (k : ℕ) (y : ℝ) :
    HasSum (fun ℓ => ∑ τ : Bool, probe partition (P A.W A.v ℓ τ * u) k y)
      (probe partition u k y) := by
  let q (τ : Bool) (ℓ : ℕ) := P A.W A.v ℓ τ * u
  have hq (τ : Bool) : Normal (q τ) := A.principal_normal τ hu
  have he : total (q true) + total (q false) = u := by
    funext ξ
    have hh := (A.levels.sum ξ).mul_right (u ξ)
    have hw : HasSum (fun ℓ => q true ℓ ξ + q false ℓ ξ) (u ξ) := by
      rw [←one_mul (u ξ)]
      apply hh.congr_fun
      intro ℓ
      simp only [q,Pi.mul_apply,Fintype.sum_bool,add_mul]
    exact (((hq true).summable ξ).tsum_add ((hq false).summable ξ)).symm.trans hw.tsum_eq
  have hp := ((hq true).probe_sum partition_bands k y).add
    ((hq false).probe_sum partition_bands k y)
  rw [←partition_bands.probe_add (hq true).continuous (hq false).continuous,he] at hp
  simpa only [Fintype.sum_bool] using hp

/-- A signed-level estimate applies first to one band, then to all bands.
This avoids interchanging the supremum and the summation over levels. -/
theorem grid_bound {F : ℤ × Site → Profile} {D E : ℝ} (hF : Normal F)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (he : ∀ k y, charge k y (Lattice.exterior A.t (observe partition k y F)) ≤ E)
    (hh : ∀ k y ℓ τ, charge k y (group A.t (observe partition k y F) ℓ τ) ≤
      D * A.wt k ℓ) : Bound partition (total F) (2*D*A.C+E) := by
  have hc := A.nonneg
  apply charge_normal (by positivity) hF.continuous
  intro k y
  have h := Lattice.split A.t (hF.probe_sum partition_bands k y)
  have hl := A.level_sum (k:=k) (y:=y) hD h (hh k y)
  exact (show charge k y (probe partition (total F) k y) ≤ _ from
    (le_of_eq (congrArg (charge k y) (sub_add_cancel
      (probe partition (total F) k y)
      (Lattice.exterior A.t (observe partition k y F))).symm)).trans
      ((charge_add _ _ _ _).trans (add_le_add hl (he k y))))

end Layout

#print axioms Layout.grid_bound
#print axioms Layout.principal_sum
end
end SectionNine
