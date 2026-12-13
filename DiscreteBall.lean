import FejerFixed
import NineBands

/-!
# The compact set of admissible integer harmonics

For each dyadic scale the inverse transform is a finite trigonometric
polynomial. Each band constraint is closed in the product topology.
To bound a fixed coordinate, one nonzero cutoff suffices. The bound may
depend on the coordinate since compactness uses the product topology.
Fejér means preserve both the reality constraint and all the band bounds.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace IntegerBands
open SectionNine Set Filter
open scoped Topology ComplexConjugate

/-- The outer window of the dyadic band. The cutoff removes the inner gap. -/
def index (k : ℕ) := Finset.Icc (-(2 * 2^k : ℤ)) (2 * 2^k)

def piece (ψ : Family) (k : ℕ) (u : Seq) (i : ℤ) : ℂ :=
  cutoff ψ k i * u i

def test (ψ : Family) (k : ℕ) (u : Seq) (y : ℝ) : ℂ :=
  poly (index k) (piece ψ k u) y

def RealSequence (u : Seq) : Prop := ∀ i, u (-i) = conj (u i)

def BandBound (ψ : Family) (R : ℝ) (u : Seq) : Prop :=
  ∀ k y, ‖test ψ k u y‖ ≤ R

def admissible (ψ : Family) (R : ℝ) : Set Seq :=
  {u | RealSequence u ∧ BandBound ψ R u}

variable {ψ : Family} {C R : ℝ} {u v : Seq}

lemma mem_index_of_ne (hp : Bands ψ C) {k : ℕ} {i : ℤ}
    (hi : cutoff ψ k i ≠ 0) : i ∈ index k := by
  have hw := hp.support k (subset_tsupport _ (Function.mem_support.mpr hi))
  have hu := abs_le.mp hw.1
  unfold dyad at hu
  rw [index, Finset.mem_Icc]
  exact_mod_cast hu

lemma some_cutoff (hp : Bands ψ C) (i : ℤ) : ∃ k, cutoff ψ k i ≠ 0 := by
  by_contra! h
  have hz : (fun k => ψ k i) = (fun _ => 0) := by
    funext k
    exact_mod_cast (show ((ψ k i:ℝ):ℂ) = 0 from h k)
  have he := hp.partition i
  rw [hz] at he
  exact one_ne_zero (he.unique hasSum_zero)

lemma test_continuous (ψ : Family) (k : ℕ) (y : ℝ) :
    Continuous (fun u => test ψ k u y) := by
  unfold test poly piece
  fun_prop

lemma test_linear (ψ : Family) (k : ℕ) (u v : Seq) (a b y : ℝ) :
    test ψ k (a • u + b • v) y = a • test ψ k u y + b • test ψ k v y := by
  simp only [test, poly, piece, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma admissible_closed (ψ : Family) (R : ℝ) : IsClosed (admissible ψ R) := by
  simp only [admissible, RealSequence, BandBound, setOf_and, setOf_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro i
    exact isClosed_eq (continuous_apply _) (by fun_prop)
  · apply isClosed_iInter
    intro k
    apply isClosed_iInter
    intro y
    exact isClosed_le (test_continuous _ _ _).norm continuous_const

lemma admissible_nonempty (ψ : Family) (hR : 0 ≤ R) : (admissible ψ R).Nonempty := by
  exact ⟨0,by intro i; simp, by intro k y; simpa [test, poly, piece] using hR⟩

lemma admissible_convex (ψ : Family) (R : ℝ) : Convex ℝ (admissible ψ R) := by
  rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩ a b ha hb hab
  constructor
  · intro i
    simp [hu i, hv i, Complex.real_smul]
  · intro k y
    rw [test_linear]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc
      _ ≤ a * R + b * R := by gcongr; exact hu' k y; exact hv' k y
      _ = R := by rw [← add_mul, hab, one_mul]

lemma BandBound.coeff (hu : BandBound ψ R u) (k : ℕ) (i : ℤ) (hp : Bands ψ C) :
    ‖piece ψ k u i‖ ≤ R := by
  by_cases hi : i ∈ index k
  · exact coefficient_bound (hu k) hi
  · have hz : cutoff ψ k i = 0 := by
      by_contra h
      exact hi (mem_index_of_ne hp h)
    simpa [piece, hz] using (norm_nonneg _).trans (hu k 0)

theorem admissible_compact (hp : Bands ψ C) (R : ℝ) :
    IsCompact (admissible ψ R) := by
  choose k hk using some_cutoff hp
  let r (i : ℤ) := R / ‖cutoff ψ (k i) i‖
  apply (isCompact_pi_infinite (s := fun i => Metric.closedBall (0:ℂ) (r i))
    (fun _ => isCompact_closedBall _ _)).of_isClosed_subset (admissible_closed _ _)
  intro u hu i
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (le_div_iff₀ (norm_pos_iff.mpr (hk i))).mpr
  simpa [piece, norm_mul, mul_comm] using hu.2.coeff (k i) i hp

/-- Averaging against the Fejér kernel cannot increase any band norm. -/
theorem admissible_project (ψ : Family) (R : ℝ) (h : ℕ) (hh : 0 < h) :
    MapsTo (project h) (admissible ψ R) (admissible ψ R) := by
  rintro u ⟨hu,hb⟩
  refine ⟨fun i => ?_, fun k y => ?_⟩
  · simp [project, fejer, hu i]
  · have he : piece ψ k (project h u) = project h (piece ψ k u) := by
      funext i
      simp [project, piece, mul_left_comm]
    rw [test, he]
    exact project_bound h hh (hb k) y

/-- Compactness and Brouwer on finite Fejér means solve the full system. -/
theorem admissible_fixed (hp : Bands ψ C) (hR : 0 ≤ R) (T : Seq → Seq)
    (hT : ContinuousOn T (admissible ψ R))
    (hm : MapsTo T (admissible ψ R) (admissible ψ R)) :
    ∃ u ∈ admissible ψ R, T u = u :=
  fejer_fixed (admissible_convex _ _) (admissible_compact hp R)
    (admissible_nonempty _ hR) (admissible_project _ _) T hT hm

#print axioms admissible_fixed

end IntegerBands

