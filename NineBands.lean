import Sampling
import UniformCorrection
import ContinuousMellin
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Weighted band estimates on the line

We use the defining inequalities for the norm. Fourier inversion controls
point evaluations. The inequalities pass to bounded pointwise limits, so
the Picard iterates can be treated directly in the function space.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section

abbrev Profile := ℝ → ℂ
abbrev Family := ℕ → ℝ → ℝ

def dyad (k : ℕ) := (2:ℝ)^k
def Window (k : ℕ) := {ξ : ℝ | |ξ| ≤ 2 * dyad k ∧ (k = 0 ∨ dyad k / 2 ≤ |ξ|)}

structure Symbol (k : ℕ) (D : ℝ) (f : Profile) : Prop where
  smooth : ContDiff ℝ 4 f
  derivative : ∀ ξ ∈ Window k, ∀ i : ℕ, i ≤ 4 →
    dyad k ^ i * ‖iteratedDeriv i f ξ‖ ≤ D

def cutoff (ψ : Family) (k : ℕ) (ξ : ℝ) := (ψ k ξ : ℂ)

structure Bands (ψ : Family) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  smooth : ∀ k, Symbol k C (cutoff ψ k)
  support : ∀ k, tsupport (cutoff ψ k) ⊆ Window k
  even : ∀ k ξ, ψ k (-ξ) = ψ k ξ
  partition : ∀ ξ, HasSum (fun k => ψ k ξ) 1

def decay (x : ℝ) := 1/(1+|x|)^2

def part (ψ : Family) (k : ℕ) (u : Profile) : Profile := cutoff ψ k * u
def probe (ψ : Family) (u : Profile) (k : ℕ) (y : ℝ) :=
  MellinSampling.inverse (part ψ k u) y

structure Bound (ψ : Family) (u : Profile) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  cont : Continuous u
  estimate : ∀ k y, ‖probe ψ u k y‖ ≤ D / (dyad k ^ 4 * (1+|y|)^2)

theorem dyad_one (k : ℕ) : 1 ≤ dyad k := one_le_pow₀ (by norm_num)

theorem dyad_pos (k : ℕ) : 0 < dyad k := zero_lt_one.trans_le (dyad_one _)

theorem decay_pos (x : ℝ) : 0 < decay x := by unfold decay;positivity

theorem integrable_decay : Integrable decay := by
  have h : Integrable (fun x : ℝ => (1+‖x‖)^(-(2:ℝ))) :=
    integrable_one_add_norm (by simp)
  unfold decay
  simpa [one_div] using h

theorem fourier_of_inverse (f : Profile) (x : ℝ) :
    𝓕 f x = MellinSampling.inverse f (-x) := by
  simpa using MellinSampling.fourier_scaled f zero_lt_one x

theorem fourier_cont {f : Profile} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous
    (L := (innerSL ℝ (E:=ℝ)).toLinearMap₁₂)
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

theorem fourier_norm (f : Profile) (x : ℝ) : ‖𝓕 f x‖ ≤ ∫ t, ‖f t‖ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply (norm_integral_le_integral_norm _).trans
  simp only [smul_eq_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]

theorem eval_of_decay {f : Profile} (hc : Continuous f) (hk : HasCompactSupport f)
    {D : ℝ} (h : ∀ y, ‖MellinSampling.inverse f y‖ ≤ D * decay y) (x : ℝ) :
    ‖f x‖ ≤ D * ∫ y, decay y := by
  have hf : Integrable f := hc.integrable_of_hasCompactSupport hk
  have hb (y : ℝ) : ‖𝓕 f y‖ ≤ D * decay y := by
    rw [fourier_of_inverse]
    simpa [decay] using h (-y)
  have hi : Integrable (𝓕 f) :=
    (integrable_decay.const_mul D).mono' (fourier_cont hf).aestronglyMeasurable
      (Eventually.of_forall hb)
  rw [←hf.fourierInv_fourier_eq hi hc.continuousAt,Real.fourierInv_eq_fourier_neg,
    ← integral_const_mul]
  exact (fourier_norm _ _).trans (integral_mono hi.norm
    (integrable_decay.const_mul D) hb)

variable {ψ : Family} {C D E : ℝ} {u v : Profile}

theorem Symbol.bound {k : ℕ} {s : Set ℝ} (hu : Symbol k D u) (hs : s ⊆ Window k) :
    MellinSampling.SymbolBound (dyad k) D s u :=
  fun x hx => ⟨hu.smooth.contDiffAt,hu.derivative x (hs hx)⟩

theorem Window.sub {k : ℕ} : Window k ⊆ Icc (-(2 * dyad k)) (2 * dyad k) :=
  fun _ h => abs_le.mp h.1

theorem Bands.cont (h : Bands ψ C) (k : ℕ) : Continuous (cutoff ψ k) :=
  (h.smooth k).smooth.continuous

theorem Bands.compact (h : Bands ψ C) (k : ℕ) : HasCompactSupport (cutoff ψ k) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_tsupport _ |>.trans ((h.support k).trans Window.sub))

theorem Bands.part_cont (h : Bands ψ C) (k : ℕ) (hu : Continuous u) :
    Continuous (part ψ k u) := (h.cont k).mul hu

theorem Bands.part_compact (h : Bands ψ C) (k : ℕ) (u : Profile) :
    HasCompactSupport (part ψ k u) := (h.compact k).mul_right


theorem summable_dyads : Summable (fun k => 1 / dyad k^4) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2^4) (by norm_num)
  exact h.congr (fun k => by
    rw [dyad,div_pow,one_pow,←pow_mul,←pow_mul,Nat.mul_comm])

def evalConstant : ℝ := (∫ y, decay y) * ∑' k, 1 / dyad k^4

theorem evalConstant_nonneg : 0 ≤ evalConstant :=
  mul_nonneg (integral_nonneg (fun y => (decay_pos y).le))
    (tsum_nonneg (fun k => one_div_nonneg.mpr (by positivity)))

theorem Bound.mono (h : Bound ψ u D) (hle : D ≤ E) : Bound ψ u E :=
  ⟨h.nonneg.trans hle,h.cont,fun k y => (h.estimate k y).trans
    (div_le_div_of_nonneg_right hle (by positivity))⟩

theorem Bound.zero (ψ : Family) (h : 0 ≤ D) : Bound ψ 0 D := by
  refine ⟨h,continuous_const,?_⟩
  intro k y
  simp only [probe,MellinSampling.inverse,part,mul_zero,Pi.zero_apply,zero_mul,integral_zero,
    norm_zero]
  positivity

theorem Bound.part_eval (hu : Bound ψ u D) (hp : Bands ψ C) (k : ℕ) (x : ℝ) :
    ‖part ψ k u x‖ ≤ (D * ∫ y, decay y) * (1 / dyad k^4) := by
  have hh (y : ℝ) : ‖MellinSampling.inverse (part ψ k u) y‖ ≤ (D / dyad k^4)*decay y := by
    apply (hu.estimate k y).trans
    unfold decay
    exact le_of_eq (by have h := dyad_pos k;field_simp)
  apply (eval_of_decay (hp.part_cont k hu.cont) (hp.part_compact k u) hh x).trans
  exact le_of_eq (by ring)

theorem Bound.eval (hu : Bound ψ u D) (hp : Bands ψ C) (x : ℝ) :
    ‖u x‖ ≤ evalConstant * D := by
  have h : HasSum (fun k => part ψ k u x) (u x) := by
    simpa only [part,Pi.mul_apply,cutoff,Complex.ofReal_one,one_mul] using
      (Complex.hasSum_ofReal.mpr (hp.partition x)).mul_right (u x)
  refine (h.norm_le_of_bounded (summable_dyads.hasSum.mul_left (D * ∫ y, decay y))
    (fun k => hu.part_eval hp k x)).trans ?_
  unfold evalConstant
  exact le_of_eq (by ring)

theorem Bands.probe_add (hp : Bands ψ C) (hu : Continuous u) (hv : Continuous v)
    (k : ℕ) (y : ℝ) : probe ψ (u+v) k y = probe ψ u k y + probe ψ v k y := by
  unfold probe MellinSampling.inverse
  erw [←integral_add
    (MellinSampling.integrable_inverse_kernel (hp.part_cont k hu) (hp.part_compact k _) y)
    (MellinSampling.integrable_inverse_kernel (hp.part_cont k hv) (hp.part_compact k _) y)]
  simp only [part, Pi.mul_apply, Pi.add_apply, mul_add,add_mul]

theorem probe_neg (ψ : Family) (u : Profile) (k : ℕ) (y : ℝ) :
    probe ψ (-u) k y = -probe ψ u k y := by
  simp only [probe,MellinSampling.inverse,part,Pi.mul_apply,Pi.neg_apply,mul_neg,neg_mul,
    integral_neg]

theorem Bound.add (hu : Bound ψ u D) (hp : Bands ψ C) (hv : Bound ψ v E) :
    Bound ψ (u+v) (D+E) := by
  refine ⟨add_nonneg hu.nonneg hv.nonneg,hu.cont.add hv.cont,?_⟩
  intro k y
  rw [hp.probe_add hu.cont hv.cont,add_div]
  exact (norm_add_le _ _).trans (add_le_add (hu.estimate _ _) (hv.estimate _ _))

theorem Bound.neg (hu : Bound ψ u D) : Bound ψ (-u) D := by
  refine ⟨hu.nonneg,hu.cont.neg,?_⟩
  intro k y
  rw [probe_neg,norm_neg]
  exact hu.estimate _ _

theorem Bound.sub (hu : Bound ψ u D) (hp : Bands ψ C) (hv : Bound ψ v E) :
    Bound ψ (u-v) (D+E) := by
  rw [sub_eq_add_neg]
  exact hu.add hp hv.neg

theorem Bound.limit (hp : Bands ψ C) {f : ℕ → Profile} (h : ∀ n, Bound ψ (f n) D)
    (hc : Continuous u) (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    Bound ψ u D := by
  refine ⟨(h 0).nonneg,hc,?_⟩
  intro k y
  have he : Tendsto (fun n => probe ψ (f n) k y) atTop (𝓝 (probe ψ u k y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖cutoff ψ k x‖ * (evalConstant * D)) ?_ ?_ ?_ ?_
    · intro n
      exact (MellinSampling.integrable_inverse_kernel (hp.part_cont k (h n).cont)
        (hp.part_compact k _) y).aestronglyMeasurable
    · exact ((hp.cont k).integrable_of_hasCompactSupport (hp.compact k)).norm.mul_const _
    · intro n
      filter_upwards with x
      simp only [part,Pi.mul_apply,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
      exact mul_le_mul_of_nonneg_left ((h n).eval hp x) (norm_nonneg _)
    · filter_upwards with x
      exact (tendsto_const_nhds.mul (ht x)).mul tendsto_const_nhds
  exact le_of_tendsto he.norm (Eventually.of_forall (fun n => (h n).estimate k y))

#print axioms Bound.eval
#print axioms Bound.limit

end
end SectionNine

