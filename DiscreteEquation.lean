import DiscreteBall
import NineQ
import NineMultiplier
import UnitDensity

/-!
# Cancellation of every integer harmonic

The map in Section 8 is the difference of the trial sequence and the
normalized rate sums, plus R/4 in coordinate zero. A band estimate on
that difference makes it a self-map. Coordinate continuity follows from
the rate formula and summability. The same fixed point solves the mean
equation and every nonzero equation, so the resulting measure is fixed
before the correction on the real line is constructed.
-/

noncomputable section
namespace IntegerBands
open SectionNine Set Filter MeasureTheory
open AtomicMellin (Units₅ Sites padicZ padicF_reflect F)
open ContinuousMellin (twist)
open scoped AtomicMellin Topology ComplexConjugate

variable {ψ : Family} {C R J U : ℝ} {B : ℝ → ℝ} {u v : Seq}

lemma test_add (ψ : Family) (k : ℕ) (u v : Seq) (y : ℝ) :
    test ψ k (u+v) y = test ψ k u y + test ψ k v y := by
  simp [test, poly, piece, mul_add, add_mul, Finset.sum_add_distrib]

lemma test_sub (ψ : Family) (k : ℕ) (u v : Seq) (y : ℝ) :
    test ψ k (u-v) y = test ψ k u y - test ψ k v y := by
  simp [test, poly, piece, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma test_neg (ψ : Family) (k : ℕ) (u : Seq) (y : ℝ) :
    test ψ k (-u) y = -test ψ k u y := by
  simp [test, poly, piece, Finset.sum_neg_distrib]

lemma BandBound.sub {D : ℝ} (hu : BandBound ψ R u) (hv : BandBound ψ D v) :
    BandBound ψ (R+D) (u-v) := by
  intro k y
  rw [test_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hu k y) (hv k y))

lemma BandBound.add {D : ℝ} (hu : BandBound ψ R u) (hv : BandBound ψ D v) :
    BandBound ψ (R+D) (u+v) := by
  intro k y
  rw [test_add]
  exact (norm_add_le _ _).trans (add_le_add (hu k y) (hv k y))

lemma BandBound.neg (hu : BandBound ψ R u) : BandBound ψ R (-u) := by
  intro k y
  rw [test_neg, norm_neg]
  exact hu k y

lemma BandBound.mono {D : ℝ} (hu : BandBound ψ R u) (hle : R ≤ D) :
    BandBound ψ D u := fun k y => (hu k y).trans hle

def target (R : ℝ) (k : ℤ) : ℂ := if k = 0 then ↑(R/4) else 0

lemma target_real (R : ℝ) : RealSequence (target R) := by
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [target, neg_zero, if_true, Complex.conj_ofReal]
  · simp [target, hk]

lemma target_bound (hp : Bands ψ C) (hR : 0 ≤ R) : BandBound ψ (R/4) (target R) := by
  have hwin : ∀ j, (0:ℝ) ∈ Window j → j = 0 := by
    intro j hj
    rcases hj.2 with h|h
    · exact h
    · rw [abs_zero] at h
      linarith [dyad_pos j]
  intro k y
  have hz : (0:ℤ) ∈ index k := by
    rw [index,Finset.mem_Icc]
    constructor <;> have : (0:ℤ) ≤ 2*2^k := by positivity
    all_goals omega
  have hc : cutoff ψ k 0 = if k = 0 then 1 else 0 := by
    split
    · next h =>
      subst k
      simpa using hp.finite_partition (x := 0) (S := {0}) (by simpa using hwin)
    · next h =>
      by_contra hn
      exact h (hwin k (hp.in_window hn))
  rw [test,poly,Finset.sum_eq_single_of_mem 0 hz]
  · simp only [piece, target, if_true, Int.cast_zero, hc, norm_mul, wave_norm, mul_one]
    split <;> simp [abs_of_nonneg hR]
    positivity
  · intro i _ hi
    simp [piece,target,hi]

/-- The normalized harmonic sums, with the sign in the paper. -/
def normalized (J U : ℝ) (B : ℝ → ℝ) (η : Measure Units₅) (k : ℤ) : ℂ :=
  twist k U * F (padicZ η J) J k / (B k : ℂ)

lemma normalized_real (hJ : 0 < J) (he : ∀ x, B (-x) = B x)
    (η : Measure Units₅) [IsProbabilityMeasure η] : RealSequence (normalized J U B η) := by
  intro k
  simp only [normalized, Int.cast_neg, twist_reflect, padicF_reflect η hJ,
    he, map_div₀, map_mul, Complex.conj_ofReal]

variable {η : Seq → Measure Units₅}

lemma normalized_continuous {K : Set Seq} (hJ : 0 < J)
    (hμ : ∀ u ∈ K, IsProbabilityMeasure (η u))
    (hc : ∀ m, ContinuousOn (fun u => padicZ (η u) J m) K) :
    ContinuousOn (fun u => normalized J U B (η u)) K := by
  apply continuousOn_pi.mpr
  intro k
  have hF : ContinuousOn (fun u => F (padicZ (η u) J) J k) K :=
    continuousOn_iff_continuous_restrict.mpr
      (UnitDensity.continuous_F (η := fun u : K => η u) hJ
        (fun u => hμ _ u.property)
        (fun m => (hc m).restrict) k)
  exact (continuousOn_const.mul hF).div_const _

/-- Solving the normalized equation recovers a positive mean and
all the zero Fourier coefficients of the logarithmic profile. -/
lemma recover {μ : Measure Units₅} (hb : ∀ x, 0 < B x)
    (heq : normalized J U B μ = target R) :
    F (padicZ μ J) J 0 = ↑(R * B 0 / 4) ∧
    ∀ k : ℤ, k ≠ 0 → F (padicZ μ J) J k = 0 := by
  have h (k : ℤ) : twist k U * F (padicZ μ J) J k = target R k * (B k:ℂ) :=
    (div_eq_iff (Complex.ofReal_ne_zero.mpr (hb k).ne')).mp (congrFun heq k)
  constructor
  · have h0 := h 0
    simp [target, twist] at h0
    rw [h0]
    push_cast
    ring
  · intro k hk
    have hk' := h k
    simp only [target, if_neg hk, zero_mul] at hk'
    exact (mul_eq_zero.mp hk').resolve_left (Complex.exp_ne_zero _)

/-- Section 8, from the uniform band error to one probability solving
every integer equation. No Lipschitz condition on the map is used. -/
theorem solve_discrete (hp : Bands ψ C) (hR : 0 < R) (hJ : 0 < J)
    (he : ∀ x, B (-x) = B x) (hb : ∀ x, 0 < B x)
    (hμ : ∀ u ∈ admissible ψ R, IsProbabilityMeasure (η u))
    (hc : ∀ m, ContinuousOn (fun u => padicZ (η u) J m) (admissible ψ R))
    (herr : ∀ u ∈ admissible ψ R,
      BandBound ψ (3*R/4) (normalized J U B (η u) - u)) :
    ∃ u ∈ admissible ψ R, 0 < R * B 0 / 4 ∧
      F (padicZ (η u) J) J 0 = ↑(R * B 0 / 4) ∧
      ∀ k : ℤ, k ≠ 0 → F (padicZ (η u) J) J k = 0 := by
  let T (u : Seq) := u - normalized J U B (η u) + target R
  have hT : ContinuousOn T (admissible ψ R) :=
    (continuousOn_id.sub (normalized_continuous hJ hμ hc)).add continuousOn_const
  have hm : MapsTo T (admissible ψ R) (admissible ψ R) := by
    intro u hu
    letI := hμ u hu
    refine ⟨?_,?_⟩
    · intro k
      simp only [T, Pi.add_apply, Pi.sub_apply, hu.1 k, target_real R k,
        normalized_real (U := U) hJ he (η u) k, map_add, map_sub]
    · have hdiff := (herr u hu).neg
      rw [neg_sub] at hdiff
      exact (hdiff.add (target_bound hp hR.le)).mono (by linarith)
  obtain ⟨u,hu,hfix⟩ := admissible_fixed hp hR.le T hT hm
  have heq : normalized J U B (η u) = target R := by
    unfold T at hfix
    have hzero : u - (u - normalized J U B (η u) + target R) = 0 := sub_eq_zero.mpr hfix.symm
    exact sub_eq_zero.mp (by simpa only [sub_add_eq_sub_sub, sub_sub_cancel] using hzero)
  exact ⟨u,hu,by have := hb 0;positivity,recover hb heq⟩

#print axioms solve_discrete

end IntegerBands

