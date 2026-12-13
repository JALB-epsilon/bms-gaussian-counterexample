import NineSamples
import NineMultiplier

/-!
# The sampling bound from a smooth cutoff

Only bands meeting the cutoff enter its inverse transform. Above level zero
these begin at a fixed fraction of the sampling rate. Their dyadic costs
sum to a constant times the inverse fourth power of that rate.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open AtomicMellin (Sites Units₅ step step_pos padicZ reflect rho)
open ContinuousMellin (Site Samples)
open Metric
open scoped AtomicMellin

def rayCost := ∑' k, 1 / dyad k^4

theorem rayCost_nonneg : 0 ≤ rayCost := tsum_nonneg (fun k => by positivity)

theorem tail_sum (j m : ℕ) :
    ∑ k ∈ Finset.Ico j m, 1 / dyad k^4 ≤ rayCost / dyad j^4 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have he (k : ℕ) : 1 / dyad (j+k)^4 = (1 / dyad k^4) / dyad j^4 := by
    unfold dyad
    rw [pow_add,mul_pow,mul_comm (_^4),div_mul_eq_div_div]
  simp only [he,← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    (summable_dyads.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)

def sampleMass (n : ℕ → ℕ) (ℓ : ℕ) := if ℓ = 0 then (1:ℝ) else 1 / (n ℓ:ℝ)^4

structure Cutoffs (S : Scheme) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  symbol : ∀ ℓ k, Symbol k M (cutoff S.θ ℓ)
  high : ∀ ℓ ξ, S.θ ℓ ξ ≠ 0 → |ξ| ≤ (S.n ℓ:ℝ)/32
  low : ∀ ℓ ξ, ℓ ≠ 0 → S.θ ℓ ξ ≠ 0 → (S.n ℓ:ℝ)/256 ≤ |ξ|

variable {C D M J : ℝ} {u : Profile} {ψ : Family} {S : Scheme}

theorem Scheme.mass_pos (S : Scheme) (ℓ : ℕ) : 0 < sampleMass S.n ℓ := by
  have h := S.pos ℓ
  unfold sampleMass
  split_ifs <;> positivity

theorem Scheme.mass_le (S : Scheme) (ℓ : ℕ) : sampleMass S.n ℓ ≤ 1 := by
  have h : 1 ≤ (S.n ℓ:ℝ) := by exact_mod_cast S.pos ℓ
  unfold sampleMass
  split_ifs
  · exact le_rfl
  · exact div_le_self zero_le_one (one_le_pow₀ h)

theorem Scheme.grid_range (S : Scheme) (i : Node S.n) : S.x i ∈ Icc (0:ℝ) 1 := by
  have h : (0:ℝ) < S.n i.1 := by exact_mod_cast S.pos _
  rw [Scheme.x,mem_Icc]
  refine ⟨by positivity, (div_le_iff₀ h).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast i.2.1.val_lt.le

theorem Cutoffs.range (h : Cutoffs S M) (ℓ : ℕ) :
    ∃ j m : ℕ, (1 / dyad j^4 ≤ 512^4 * sampleMass S.n ℓ) ∧
      ∀ ξ, S.θ ℓ ξ ≠ 0 → ∀ k, ξ ∈ Window k → k ∈ Finset.Ico j m := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (S.n ℓ:ℝ) (by norm_num : (1:ℝ)<2)
  have hn : (1:ℝ) ≤ S.n ℓ := by exact_mod_cast S.pos _
  have hi (ξ : ℝ) (hξ : S.θ ℓ ξ ≠ 0) (k : ℕ) (hk : ξ ∈ Window k) : k < m := by
    by_contra! hn'
    have h' := lt_of_lt_of_le (show (S.n ℓ:ℝ)<dyad m from hm) (dyad_mono hn')
    rcases hk.2 with he|he
    · rw [he] at h'
      norm_num [dyad] at h'
      exact (S.pos ℓ).ne' h'
    · linarith [h.high _ _ hξ]
  by_cases hz : ℓ = 0
  · refine ⟨0,m,?_,fun ξ hξ k hk => Finset.mem_Ico.mpr ⟨Nat.zero_le _,hi _ hξ _ hk⟩⟩
    norm_num [dyad,sampleMass,hz]
  have he : ∃ j, (S.n ℓ:ℝ)/512 ≤ dyad j :=
    ⟨m, by unfold dyad;linarith⟩
  let j := Nat.find he
  have hj : (S.n ℓ:ℝ)/512 ≤ dyad j := Nat.find_spec he
  refine ⟨j,m,?_,?_⟩
  · have hn' : (0:ℝ) < S.n ℓ := by linarith
    rw [sampleMass,if_neg hz,mul_one_div,div_le_div_iff₀
      (pow_pos (dyad_pos _) _) (by positivity),one_mul, ←mul_pow]
    gcongr
    linarith
  · intro ξ hξ k hk
    refine Finset.mem_Ico.mpr ⟨Nat.find_min' he ?_,hi _ hξ _ hk⟩
    linarith [h.low ℓ ξ hz hξ,hk.1]

theorem Cutoffs.split (h : Cutoffs S M) (hp : Bands ψ C) (ℓ : ℕ) (u : Profile) :
    ∃ j m : ℕ, (1 / dyad j^4 ≤ 512^4 * sampleMass S.n ℓ) ∧
      part S.θ ℓ u = ∑ k ∈ Finset.Ico j m, part ψ k (part S.θ ℓ u) := by
  obtain ⟨j,m,hj,hm⟩ := h.range ℓ
  refine ⟨j,m,hj,?_⟩
  funext ξ
  rw [Finset.sum_apply]
  by_cases hξ : S.θ ℓ ξ = 0
  · simp [part,cutoff,hξ]
  · simp only [part, Pi.mul_apply, ← Finset.sum_mul,hp.finite_partition (hm ξ hξ),one_mul]

def sampleConstant (C M : ℝ) := multConstant C * M * rayCost * 512^4 * 4

theorem sampleConstant_nonneg (hC : 0 ≤ C) (hM : 0 ≤ M) : 0 ≤ sampleConstant C M := by
  have := multConstant_nonneg hC
  have := rayCost_nonneg
  unfold sampleConstant
  positivity


theorem Cutoffs.band_sample (h : Cutoffs S M) (hp : Bands ψ C) (hu : Bound ψ u D)
    (ℓ : ℕ) (y : ℝ) :
    ‖MellinSampling.inverse (part S.θ ℓ u) y‖ ≤
    multConstant C * M * D / (1+|y|)^2 * (rayCost * (512^4 * sampleMass S.n ℓ)) := by
  obtain ⟨j,m,hj,hm⟩ := h.split hp ℓ u
  have hv : Continuous (part S.θ ℓ u) := (S.cut_cont ℓ).mul hu.cont
  have hd := hu.nonneg
  have hc := multConstant_nonneg hp.nonneg
  have hh := h.nonneg
  have hr := rayCost_nonneg
  rw [hm,inverse_sum (fun k _ => hp.part_cont k hv) (fun k _ => hp.part_compact k _)]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := (multConstant C * M * D / (1+|y|)^2) *
    (∑ k ∈ Finset.Ico j m, 1 / dyad k^4))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    apply (hu.mul_part hp hh (h.symbol ℓ k) y).trans
    exact le_of_eq (by rw [mul_comm (dyad k^4),div_mul_eq_div_div,mul_one_div])
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (tail_sum _ _).trans
    rw [div_eq_mul_one_div rayCost]
    exact mul_le_mul_of_nonneg_left hj hr

theorem grid_loss {g x : ℝ} (hx : x ∈ Icc 0 1) :
    (1 + |g|)^2 ≤ 4 * (1+|g-x|)^2 := by
  have h := abs_add_le (g-x) x
  rw [sub_add_cancel,abs_of_nonneg hx.1] at h
  rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←mul_pow]
  gcongr
  linarith [hx.2,abs_nonneg (g-x)]

theorem Cutoffs.sample (h : Cutoffs S M) (hp : Bands ψ C) (hu : Bound ψ u D)
    (g : ℤ) (i : Node S.n) :
    ‖S.sample u g i‖ ≤ sampleConstant C M * sampleMass S.n i.1 * D / (1+|(g:ℝ)|)^2 := by
  rw [S.sample_norm]
  apply (h.band_sample hp hu _ _).trans
  let d := multConstant C * M * D * (rayCost * (512^4 * sampleMass S.n i.1))
  have hd : 0 ≤ d := by
    have := h.nonneg
    have := hu.nonneg
    have := multConstant_nonneg hp.nonneg
    have := rayCost_nonneg
    have := S.mass_pos i.1
    unfold d
    positivity
  rw [div_mul_eq_mul_div, show sampleConstant C M * sampleMass S.n i.1 * D =
    d*4 by unfold d sampleConstant;ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc d]
  exact mul_le_mul_of_nonneg_left (grid_loss (S.grid_range i)) hd

/-- Scaled derivative and support bounds for the cutoffs imply the
uniform weighted estimate for all signed grid samples. -/
theorem Cutoffs.estimates (h : Cutoffs S M) (hp : Bands ψ C)
    (hs : Summable (fun i : Node S.n => sampleMass S.n i.1 / rho 5 J ^ S.grid.level i)) :
    SampleBounds S ψ J (sampleConstant C M) (sampleMass S.n) :=
  ⟨sampleConstant_nonneg hp.nonneg h.nonneg,fun ℓ => (S.mass_pos ℓ).le,
    S.mass_le,hs,fun hu => h.sample hp hu⟩

#print axioms Cutoffs.estimates

end
end SectionNine

