import SiteSamples
import SiteTails

/-!
# The amplitudes and frequency increments of the return construction

The full inverse-square mass determines the common translation U. We
choose the first frequency to have odd phase. All later frequencies
are fixed by the exact ratio of consecutive grid weights. The record
Ready collects the eventual scalar estimates used below and in Section 6.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


/-- The total mass before rescaling the classes. -/
def Wstar : ℝ := ∑' m : Sites 5, 1 / (m.val:ℝ)^2

def U : ℝ := -Real.log (Wstar * S.M 0 ^ 2 / (2*S.N)) / (2 * Real.log 5)

def W (ℓ : ℕ) : ℝ := (S.n ℓ:ℝ) * Real.exp (-(2 * Real.log 5) * S.U) / (S.M ℓ)^2

def k (ℓ : ℕ) : ℝ := S.n ℓ / 64

def loss (ℓ : ℕ) : ℝ := 2 * (S.jump ℓ:ℝ) * Real.log 5 - Real.log 2

def increment : ℕ → ℝ
  | 0 => 0
  | ℓ+1 => S.loss ℓ / (2 * π * S.k ℓ)

def phaseIndex : ℕ := ⌊(Real.log S.N)^2 * Real.log 5 / π⌋₊

def vBase : ℝ := (2*(S.phaseIndex:ℝ)+1)*π / (2 * Real.log 5)

def v (ℓ : ℕ) : ℝ := S.vBase + ∑ i ∈ Finset.range ℓ, S.increment (i+1)

def vInf : ℝ := S.vBase + ∑' i : ℕ, S.increment (i+1)

@[simp] lemma v_zero : S.v 0 = S.vBase := by simp [v]

lemma v_succ (ℓ : ℕ) : S.v (ℓ+1) = S.v ℓ + S.increment (ℓ+1) := by
  rw [v,v,Finset.sum_range_succ,add_assoc]

/-- The scalar bounds used for the early character levels and for the
dyadic frequency envelope. The scale need only be sufficiently large. -/
structure Ready : Prop where
  U_neg : S.U < 0
  U_le : -S.U ≤ (S.N:ℝ)^(1/1000:ℝ)
  base_one : 1 ≤ S.v 0
  base_le : S.v 0 ≤ (S.N:ℝ)^(1/1000:ℝ)
  v_le : ∀ ℓ, S.v ℓ ≤ (S.N:ℝ)^(1/25:ℝ)
  vInf_le : S.vInf ≤ (S.N:ℝ)^(1/25:ℝ)
  first : 1 ≤ S.increment 1 ∧ S.increment 1 ≤ (S.N:ℝ)^(3/100:ℝ)
  second : (S.N:ℝ)^(-(2/5):ℝ) ≤ S.increment 2 ∧
    S.increment 2 ≤ (S.N:ℝ)^(-(39/100):ℝ)
  later : ∀ ℓ, 3 ≤ ℓ → 0 ≤ S.increment ℓ ∧
    S.increment ℓ ≤ (S.n ℓ:ℝ)^(-(79/100):ℝ)
  loss_le : ∀ ℓ, S.loss ℓ ≤ (S.N:ℝ)^(11/10:ℝ)

end SectionFive.Scale
