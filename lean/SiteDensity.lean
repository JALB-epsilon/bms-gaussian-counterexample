import CyclicRestore
import SiteBalance

/-!
# The actual density layers on the signed dyadic grids

Given the root signs, J and the target displacement array, the definitions
below build every layer. The first three are products. All later layers use
the full cyclic group, clipping and exact coefficient restoration.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity SparseSpectrum
open RieszDigits (both Hermitian Blocks)
open AtomicMellin (Sites rho Units₅ step)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionFive.Scale
variable (S : Scale)

abbrev Shift := ∀ ℓ, ZMod (S.n ℓ) → ℂ

/-- The target on the positive branch, with the sign of the site already
included in the construction of the integer representative. -/
def prescribed (U : ℝ) (v : ℕ → ℝ) (δ : S.Shift) : S.Shift :=
  fun ℓ r => (U:ℂ) + S.x ℓ r - (v ℓ:ℂ)*I + δ ℓ r

def Admissible (δ : S.Shift) : Prop :=
  ∀ ℓ r, ‖δ ℓ r‖ ≤ 1/(S.N:ℝ)^12 * (if ℓ=0 then 1 else 1/(S.n ℓ:ℝ))

def change (s : S.Signs) (J : ℝ) (h : S.Shift) (ℓ : ℕ) : ZMod (S.n ℓ) × Bool → ℂ :=
  (S.tree s).changeAt J h ℓ

lemma change_paired (s : S.Signs) (J : ℝ) (h : S.Shift) (ℓ : ℕ) :
    Hermitian (S.change s J h ℓ) :=
  fun i => (S.tree s).changeAt_flip J h ℓ (i,true)

theorem blocks (s : S.Signs) (ℓ : ℕ) (hℓ : ℓ ≤ 2) :
    Blocks (both ((S.tree s).site ℓ)) (S.M ℓ) (S.M ℓ/(100*S.N)) (S.H ℓ) S.e := by
  have hm := S.M_pos ℓ
  have hn := S.real_pos
  have hn' := S.real_large
  refine ⟨hm,S.H_first _,by have := S.e_large; omega,S.light ℓ,?_,
    S.tree_separation s hℓ,⟨by positivity,?_⟩,?_⟩
  · rintro ⟨i,b⟩
    have hh := S.tree_size s ℓ i
    cases b <;> simp [both,signed,AtomicMellin.reflect] <;> constructor <;> linarith
  · exact div_le_div_of_nonneg_left hm.le (by norm_num) (by linarith)
  have hx : 500*(S.N:ℝ) ≤ (5:ℝ)^S.e := by
    have hu : (S.N:ℝ)^3 ≤ (5:ℝ)^S.e :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ (S.N:ℝ)) (by decide : 3 ≤ 20)).trans S.e_power.1
    have hh := mul_le_mul_of_nonneg_right
      (by nlinarith : 500 ≤ (S.N:ℝ)^2) hn.le
    nlinarith [hh]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hx hm.le]

theorem late_sites (s : S.Signs) (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    CyclicModes.Late (S.H ℓ-1) (S.M ℓ) ((S.tree s).site ℓ) := by
  have hh := S.H_first ℓ
  refine ⟨by omega,?_,S.light ℓ,S.tree_size s ℓ,?_,?_⟩
  · exact S.d_exp.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤5) (Nat.le_add_left _ _))
  · exact fun i j he => (S.tree s).distinct ℓ i j he
  exact S.tree_energy s (by omega)

def clipHeight (ℓ : ℕ) := (S.n ℓ:ℝ)^(-(1/100):ℝ)

def layers (s : S.Signs) (J : ℝ) (h : S.Shift) (ℓ : ℕ) : Layer :=
  if hℓ : ℓ ≤ 2 then
    (S.blocks s ℓ hℓ).early J (S.q ℓ) (S.change s J h ℓ)
  else
    (S.late_sites s ℓ (by omega)).late J (S.change s J h ℓ) (S.clipHeight ℓ)

variable {X : Type*} [TopologicalSpace X]

theorem prescribed_continuous (U : ℝ) (v : ℕ → ℝ) {δ : X → S.Shift}
    (hc : ∀ ℓ i, Continuous (fun z => δ z ℓ i)) (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    Continuous (fun z => S.prescribed U v (δ z) ℓ i) :=
  continuous_const.add (hc _ _)

theorem change_continuous (s : S.Signs) (J : ℝ) {h : X → S.Shift}
    (hc : ∀ ℓ i, Continuous (fun z => h z ℓ i))
    (ℓ : ℕ) (i : ZMod (S.n ℓ) × Bool) : Continuous (fun z => S.change s J (h z) ℓ i) := by
  have hs (ℓ : ℕ) (i : (S.tree s).Label ℓ) :
      Continuous (fun z => (S.tree s).signedValue (h z) ℓ i) := by
    rcases i with ⟨i,b⟩
    cases b
    · exact (hc ℓ i).star
    exact hc ℓ i
  have hp : Continuous (fun z => (S.tree s).previous (h z) ℓ i) := by
    cases ℓ with
    | zero => exact continuous_const
    | succ ℓ => exact hs ℓ _
  have ht {g : X → ℂ} (hg : Continuous g) :
      Continuous (fun z => Tree.targetRate J (g z)) :=
    continuous_const.mul (continuous_const.mul hg).cexp
  exact (ht (hs ℓ i)).sub (ht hp)

theorem layers_continuous (s : S.Signs) {J : ℝ} (hJ : 0 < J) {h : X → S.Shift}
    (hc : ∀ ℓ i, Continuous (fun z => h z ℓ i)) (ℓ : ℕ) (m : Sites 5) :
    Continuous (fun z => increment J m (S.layers s J (h z) ℓ)) := by
  have hB := S.change_continuous s J hc ℓ
  by_cases hℓ : ℓ ≤ 2
  · simp_rw [layers,dif_pos hℓ]
    exact (S.blocks s ℓ hℓ).early_continuous_coeff hJ _ _ hB
  simp_rw [layers,dif_neg hℓ]
  exact (S.late_sites s ℓ (by omega)).continuous_coeff hJ _ _ (fun i => (hB i).div_const _)

#print axioms blocks
#print axioms late_sites
#print axioms layers_continuous
end SectionFive.Scale
