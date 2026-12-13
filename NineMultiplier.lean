import NineConvolution

/-!
# Multiplication on a dyadic band

The product on the output band uses at most five input bands. Their
scales differ by a factor at most four. The convolution inequality then
retains the weight in the space variable.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section

variable {ψ : Family} {C D M : ℝ} {k j : ℕ} {f u : Profile}

def neighbors (k : ℕ) : Finset ℕ := Finset.Icc (k-2) (k+2)

theorem neighbors_card (k : ℕ) : (neighbors k).card ≤ 5 := by
  rw [neighbors,Nat.card_Icc]
  omega

theorem dyad_mono {i j : ℕ} (h : i ≤ j) : dyad i ≤ dyad j :=
  pow_le_pow_right₀ (by norm_num) h

theorem dyad_close (h : j ∈ neighbors k) : dyad k ≤ 4 * dyad j := by
  have h' := Finset.mem_Icc.mp h
  apply (dyad_mono (show k ≤ j+2 by omega)).trans
  unfold dyad
  rw [pow_add]
  exact le_of_eq (by ring)

theorem Window.close {x : ℝ} (hk : x ∈ Window k) (hj : x ∈ Window j) : k ≤ j+2 := by
  by_contra! h
  have h1 := dyad_mono (show j+3 ≤ k by omega)
  have h2 := hk.2.resolve_left (by omega)
  have h3 := hj.1
  rw [show dyad (j+3) = dyad j * 8 by unfold dyad;rw [pow_add];ring] at h1
  linarith [dyad_pos j]

theorem Bands.in_window (hp : Bands ψ C) {x : ℝ} (h : cutoff ψ k x ≠ 0) :
    x ∈ Window k :=
  hp.support k (subset_tsupport _ h)

theorem Bands.partition_at (hp : Bands ψ C) (x : ℝ) :
    HasSum (fun k => cutoff ψ k x) 1 := by
  simpa only [cutoff,Complex.ofReal_one] using Complex.hasSum_ofReal.mpr (hp.partition x)

theorem Bands.finite_partition (hp : Bands ψ C) {x : ℝ} {S : Finset ℕ}
    (h : ∀ j, x ∈ Window j → j ∈ S) : ∑ j ∈ S, cutoff ψ j x = 1 := by
  rw [← (hp.partition_at x).tsum_eq]
  symm
  exact tsum_eq_sum (fun j hj => by
    by_contra hn
    exact hj (h j (hp.in_window hn)))

theorem Bands.neighbor_sum (hp : Bands ψ C) (k : ℕ) (u f : Profile) :
    part ψ k (f * u) = ∑ j ∈ neighbors k, part ψ k f * part ψ j u := by
  funext x
  rw [Finset.sum_apply]
  by_cases hx : cutoff ψ k x = 0
  · simp [part,hx]
  have h := hp.finite_partition (x:=x) (S:=neighbors k) (fun j hj => by
    have h1 := Window.close (hp.in_window hx) hj
    have h2 := Window.close hj (hp.in_window hx)
    exact Finset.mem_Icc.mpr ⟨by omega,h2⟩)
  simp only [part,Pi.mul_apply]
  rw [← Finset.mul_sum,← Finset.sum_mul,h,one_mul,mul_assoc]

theorem inverse_sum {ι : Type} {v : ι → Profile} {S : Finset ι}
    (hc : ∀ i ∈ S, Continuous (v i)) (hk : ∀ i ∈ S, HasCompactSupport (v i)) (y : ℝ) :
    MellinSampling.inverse (∑ i ∈ S, v i) y = ∑ i ∈ S, MellinSampling.inverse (v i) y := by
  unfold MellinSampling.inverse
  simp only [Finset.sum_apply,Finset.sum_mul]
  exact integral_finset_sum S (fun i hi =>
    MellinSampling.integrable_inverse_kernel (hc i hi) (hk i hi) y)

theorem Bands.kernel (hp : Bands ψ C) (hM : 0 ≤ M) (hf : Symbol k M f) (x : ℝ) :
    ‖MellinSampling.inverse (part ψ k f) x‖ ≤
      1024*C*M*dyad k/(1+dyad k*|x|)^4 :=
  MellinSampling.real_kernel (dyad_pos _) hp.nonneg hM
    ((hp.support _).trans Window.sub)
    ((hp.smooth _).bound (hp.support _)) (hf.bound (hp.support _)) _

def multConstant (C : ℝ) := 5*1024*C*4^4*decayMass

theorem multConstant_nonneg (hC : 0 ≤ C) : 0 ≤ multConstant C := by
  have := decayMass_nonneg
  unfold multConstant
  positivity

theorem Bound.mul_part (hu : Bound ψ u D) (hp : Bands ψ C) (hM : 0 ≤ M)
    (hf : Symbol k M f) (y : ℝ) :
    ‖probe ψ (f * u) k y‖ ≤ multConstant C * M * D / (dyad k^4 * (1+|y|)^2) := by
  have hD := hu.nonneg
  have hC := hp.nonneg
  have hk := dyad_pos k
  let B := 1024*C*M
  have hB : 0 ≤ B := by unfold B; positivity
  have hi (j : ℕ) (hj : j ∈ neighbors k) (t : ℝ) :
      ‖MellinSampling.inverse (part ψ j u) t‖ ≤ (4^4*D/dyad k^4)/(1+|t|)^2 := by
    apply (hu.estimate j t).trans
    have hh := dyad_close hj
    have hj' := dyad_pos j
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,mul_comm D]
    apply mul_le_mul_of_nonneg_right _ hD
    rw [←mul_pow]
    gcongr
  let G := fun j => part ψ k f * part ψ j u
  have hc (j : ℕ) : Continuous (G j) :=
    (hp.part_cont k hf.smooth.continuous).mul (hp.part_cont j hu.cont)
  have hm (j : ℕ) : HasCompactSupport (G j) := (hp.part_compact k f).mul_right
  have hv (j : ℕ) (hj : j ∈ neighbors k) :
      ‖MellinSampling.inverse (G j) y‖ ≤ B*(4^4*D/dyad k^4)*decayMass / (1+|y|)^2 :=
    single_band (dyad_one _) hB (by positivity) (hp.part_cont k hf.smooth.continuous)
      (hp.part_cont j hu.cont) (hp.part_compact k _) (hp.part_compact j _)
      (hp.kernel hM hf) (hi j hj) y
  rw [probe,hp.neighbor_sum k u f,inverse_sum (fun j _ => hc j) (fun j _ => hm j)]
  have hm' := decayMass_nonneg
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ hv).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right
    (show ((neighbors k).card:ℝ) ≤ 5 by exact_mod_cast neighbors_card k) (by positivity)).trans
  unfold B multConstant
  exact le_of_eq (by field_simp)

#print axioms Bound.mul_part

end
end SectionNine

