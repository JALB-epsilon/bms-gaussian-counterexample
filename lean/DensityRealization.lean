import DensityFactors

/-!
# The Section 6 probability for all admissible target arrays

The signed sites and all numerical estimates are supplied by the
concrete schedules. These theorems prove exact prescribed displacements,
a nonreal rate, and continuity of every signed harmonic. No cancellation
of those harmonics is assumed at this stage.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitDensity SectionSix.Tree RieszDigits
open AtomicMellin (Sites rho Units₅ step padicZ displacement)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionFive.Scale
variable (S : Scale)

def layerArray (s : S.Signs) (J : ℝ) (δ : S.Shift) :=
  S.layers s J (S.prescribed S.U S.v δ)

def eta (s : S.Signs) (J : ℝ) (δ : S.Shift) : Measure Units₅ :=
  law (S.layerArray s J δ)

def awayError (ℓ : ℕ) := if ℓ ≤ 2 then S.earlyError ℓ else 1/(S.n ℓ:ℝ)

def mixingError (ℓ : ℕ) := if ℓ ≤ 2 then S.earlyError ℓ else 0

def negLimit (ℓ : ℕ) := if ℓ ≤ 2 then 1/(S.N:ℝ)^(1/1000:ℝ) else 1/4

lemma late_depth {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : S.D ℓ = S.H ℓ := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hℓ
  rw [add_comm 3 j,S.D_eq,q]
  simp

namespace DensityInputs
variable {S : Scale} {J : ℝ} {δ : S.Shift} {s : S.Signs} (h : S.DensityInputs J δ)
local notation "Hₛ" => S.prescribed S.U S.v δ
include h

theorem localized (hs : S.Balanced s) (ℓ : ℕ) :
    Localized J (S.M ℓ) (S.H ℓ) (S.D ℓ) (S.awayError ℓ) (S.mixingError ℓ)
      (S.negLimit ℓ) ((S.tree s).anchor ℓ) (S.rateChange s J δ ℓ) (S.layerArray s J δ ℓ) := by
  unfold layerArray layers awayError mixingError negLimit
  split
  · next hℓ =>
    rw [S.D_eq]
    exact ((S.blocks s ℓ hℓ).early_localized h.J_pos (S.q_pos ℓ) (h.factors hs hℓ)).weaken
      (h.earlyError_bound hℓ) (h.earlyError_bound hℓ) (h.lower_multiplier hℓ)
  next hℓ =>
    have hl : 3 ≤ ℓ := by omega
    have he := (S.late_sites s ℓ hl).localized h.J_pos (S.change_paired _ _ _ _)
      (h.late_size s hl) (S.height_pos ℓ)
    rw [ZMod.card] at he
    have hh : S.H ℓ - 1 + 1 = S.H ℓ := by have := S.H_first ℓ; omega
    rw [hh] at he
    rw [S.late_depth hl]
    exact he.weaken (S.cost_le h.large ℓ) le_rfl le_rfl

lemma deficit (hs : S.Balanced s) (ℓ : ℕ) (hℓ : ℓ ≤ 2) (u : Units₅) :
    -(1/8) ≤ (S.layerArray s J δ ℓ u).re := by
  rw [layerArray,layers,dif_pos hℓ]
  exact ((S.blocks s ℓ hℓ).early_lower (S.q_pos ℓ) (h.factors hs hℓ) u).2

lemma tail_bound (s : S.Signs) (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (u : Units₅) :
    ‖S.layerArray s J δ ℓ u‖ ≤ 42*S.clipHeight ℓ := by
  rw [layerArray,layers,dif_neg (by omega : ¬ℓ ≤ 2)]
  have he := (S.late_sites s ℓ hℓ).bound (h.late_size s hℓ) (S.height_pos ℓ) u
  rw [ZMod.card] at he
  apply he.trans
  have hn : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos ℓ)
  have hx := mul_le_mul_of_nonneg_left (S.cost_bound h.large ℓ) hn.le
  rw [mul_div_cancel₀ _ hn.ne'] at hx
  rw [show (S.tree s).n = S.n from rfl]
  linarith

theorem valid (hs : S.Balanced s) : Valid (S.layerArray s J δ) :=
  S.valid_of_bounds h.large (fun ℓ => (h.localized hs ℓ).continuous)
    (fun ℓ => (h.localized hs ℓ).real) (fun ℓ => (h.localized hs ℓ).mean)
    (h.deficit hs) (h.tail_bound s)

/-- The layers realize the prescribed increments on their cores, uniformly in δ.
The full density attains the rates at the signed sites by Realization.at_site. -/
theorem realization (hs : S.Balanced s) :
    (S.tree s).Realization J Hₛ (S.layerArray s J δ) :=
  ⟨h.J_pos,h.valid hs,h.branch s,fun ℓ => (h.localized hs ℓ).core,
    fun ℓ => (h.localized hs ℓ).small⟩

theorem probability (hs : S.Balanced s) : IsProbabilityMeasure (S.eta s J δ) :=
  (h.valid hs).probability

theorem at_site (hs : S.Balanced s) (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    displacement (padicZ (S.eta s J δ) J) J ((S.tree s).site ℓ i) = Hₛ ℓ i :=
  (h.realization hs).prescribed ℓ i

theorem nonreal (hs : S.Balanced s) (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    (padicZ (S.eta s J δ) J ((S.tree s).site ℓ i)).im ≠ 0 := by
  apply (h.realization hs).nonreal
  have he := (Complex.abs_im_le_norm _).trans (h.perturb_le ℓ i)
  have hn : 1 < (S.n ℓ:ℝ) := by
    have ht : (S.N:ℝ) ≤ S.n ℓ := by exact_mod_cast S.n_large ℓ
    linarith [S.real_large]
  have hu := (div_lt_one (zero_lt_one.trans hn)).mpr hn
  change (Hₛ ℓ i).im ≠ 0
  simp only [prescribed,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re,Complex.I_im]
  linarith [(abs_le.mp he).2,h.v_lower ℓ]

end DensityInputs

variable {X : Type*} [TopologicalSpace X] {S : Scale} {s : S.Signs} {J : ℝ} {δ : X → S.Shift}

theorem eta_continuous (hs : S.Balanced s) (hJ : 0 < J)
    (h : ∀ x, S.DensityInputs J (δ x)) (hc : ∀ ℓ i, Continuous (fun x => δ x ℓ i))
    (m : Sites 5) : Continuous (fun x => padicZ (S.eta s J (δ x)) J m) :=
  Tree.continuity (fun x => (h x).realization hs) hJ
    (fun m ℓ => S.layers_continuous s hJ (S.prescribed_continuous S.U S.v hc) ℓ m) m

/-- Pointwise continuity in every displacement coordinate suffices for
the full harmonic, even though the set of integers in it is infinite. -/
theorem harmonic_continuous (hs : S.Balanced s) (hJ : 0 < J)
    (h : ∀ x, S.DensityInputs J (δ x)) (hc : ∀ ℓ i, Continuous (fun x => δ x ℓ i)) (k : ℤ) :
    Continuous (fun x => AtomicMellin.F (padicZ (S.eta s J (δ x)) J) J k) :=
  UnitDensity.continuous_F hJ (fun x => (h x).probability hs)
    (eta_continuous hs hJ h hc) k

#print axioms DensityInputs.localized
#print axioms DensityInputs.realization
#print axioms DensityInputs.nonreal
#print axioms harmonic_continuous
end SectionFive.Scale
