import EightBase
import CircleMultiplier

/-!
# The finite displacements in equation (8.1)

The cutoff confines the synthesis to |j| ≤ n/32. The conjugate
condition on the input gives the displacement at the opposite site.
The map at each grid point is a finite continuous function of u.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SectionEight

open IntegerBands SignedGrid SectionSeven SectionNine Filter
open SectionFive (Scale)
open scoped Topology ComplexConjugate

variable (S : Scale)

def indices (ℓ : ℕ) : Finset ℤ :=
  Finset.Icc (-((S.n ℓ / 32 : ℕ):ℤ)) ((S.n ℓ / 32 : ℕ):ℤ)

lemma index_iff (ℓ : ℕ) (i : ℤ) :
    i ∈ indices S ℓ ↔ 32*i.natAbs ≤ S.n ℓ := by
  rw [indices,Finset.mem_Icc]
  omega

lemma index_neg (ℓ : ℕ) (i : ℤ) : i ∈ indices S ℓ ↔ -i ∈ indices S ℓ := by
  simp only [index_iff, Int.natAbs_neg]

def theta (ℓ : ℕ) (i : ℤ) := levelCut S.n ℓ i

lemma theta_even (ℓ : ℕ) (i : ℤ) : theta S ℓ (-i) = theta S ℓ i := by
  rw [theta, Int.cast_neg,levelCut_even]; rfl

lemma theta_off (ℓ : ℕ) (i : ℤ) (hi : i ∉ indices S ℓ) : theta S ℓ i = 0 := by
  rw [index_iff] at hi
  unfold theta
  apply levelCut_high S.n S.n_pos
  rw [div_le_iff₀ (by norm_num),mul_comm]
  have hh : (S.n ℓ:ℝ) ≤ 32 * (i.natAbs:ℝ) := by exact_mod_cast (le_of_not_ge hi)
  simpa only [Nat.cast_natAbs,Int.cast_abs] using hh

def displacement (u : Seq) : S.Shift := fun ℓ =>
  delta a (a*S.v ℓ) (indices S ℓ) (theta S ℓ) u

lemma displacement_cont (ℓ : ℕ) (r : ZMod (S.n ℓ)) :
    Continuous (fun u : Seq => displacement S u ℓ r) := by
  unfold displacement delta synth
  fun_prop

lemma displacement_signed {u : Seq} (hu : RealSequence u) (ℓ : ℕ) (r : ZMod (S.n ℓ)) (τ : Bool) :
    SectionSix.paired (displacement S u ℓ r) τ =
    delta a (sign τ * (a*S.v ℓ)) (indices S ℓ) (theta S ℓ) u r := by
  cases τ
  · simp only [SectionSix.paired, Bool.false_eq_true, if_false, sign, neg_one_mul,displacement]
    exact (delta_conj _ _ _ _ _ (index_neg S ℓ) (theta_even S ℓ) hu r).symm
  · simp [sign,SectionSix.paired,displacement]

lemma rate_integer (i : ℤ) : rate a i = affine i := by
  unfold rate affine
  push_cast
  ring

def division (ℓ : ℕ) : Profile := fun ξ => cutoff (levelCut S.n) ℓ ξ / affine ξ

lemma division_at (ℓ : ℕ) (i : ℤ) (u : Seq) :
    samples (division S ℓ) i * u i = theta S ℓ i * u i / rate a i := by
  simp only [samples,division,rate_integer,cutoff,theta]
  ring

lemma wave_neg {n : ℕ} [NeZero n] (i : ℤ) (r : ZMod n) :
    wave i (-(r.val/(n:ℝ))) = mode (-i) r := by
  rw [mode_formula,wave]
  push_cast
  congr 1
  ring

theorem synthesis (ℓ : ℕ) (u : Seq) (r : ZMod (S.n ℓ)) :
    displacement S u ℓ r = phase (-(a*S.v ℓ)) *
      poly (indices S ℓ) (samples (division S ℓ) * u) (-(r.val / (S.n ℓ:ℝ))) := by
  simp only [displacement,delta,synth,poly,Pi.mul_apply,division_at,wave_neg]

lemma grid_phase (ℓ : ℕ) (τ : Bool) :
    phase (sign τ * (a*S.v ℓ)) = phaseRatio S.v ℓ τ := rfl

lemma a_pos : 0 < a := by
  unfold a
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end SectionEight
