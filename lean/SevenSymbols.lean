import NineTree

/-!
# Shared symbols for the integer and real frequency equations

The functions in this file use frequency ξ in cycles per unit length.
The Fourier sign in T removes the common translation U and the position
of the node. The sign in P is positive for the true Boolean branch.
The error assumptions are estimates of four ordinary derivatives.
-/

namespace SectionSeven

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open SectionNine
open SectionFive (Scale)
open SectionSix (Tree)
open AtomicMellin (Units₅)
open ContinuousMellin (Site twist)
open scoped AtomicMellin

def a : ℝ := 2 * Real.log 5

def branch (W v : ℕ → ℝ) (ℓ : ℕ) (τ : Bool) (ξ : ℝ) : ℝ :=
  W ℓ * Real.exp (2 * π * sign τ * v ℓ * ξ)

def envelope (W v : ℕ → ℝ) (ξ : ℝ) :=
  ∑' ℓ, ∑ τ : Bool, branch W v ℓ τ ξ

def P (W v : ℕ → ℝ) (ℓ : ℕ) (τ : Bool) (ξ : ℝ) : ℂ :=
  ((branch W v ℓ τ ξ / envelope W v ξ : ℝ) : ℂ)

def X (n : ℕ → ℕ) (k ℓ : ℕ) := dyad k / n ℓ

def levelWeight (n : ℕ → ℕ) (E : ℕ → ℕ → ℝ) (k ℓ : ℕ) :=
  (1 + X n k ℓ)^6 * Real.exp (X n k ℓ) * E k ℓ

abbrev baseSymbol := SectionNine.baseSymbol

def T (η : Measure Units₅) (J U : ℝ) (B : ℝ → ℝ)
    (S : Scheme) (i : Node S.n) (m : Site) (ξ : ℝ) : ℂ :=
  (S.n i.1:ℂ) * twist ξ (U + S.x i) / (B ξ:ℂ) * baseSymbol η J ξ m

def outside (η : Measure Units₅) (J U : ℝ) (B : ℝ → ℝ) (m : Site) (ξ : ℝ) : ℂ :=
  twist ξ U / (B ξ:ℂ) * baseSymbol η J ξ m

def main (W v : ℕ → ℝ) (S : Scheme) (i : Node S.n) (ξ : ℝ) : ℂ :=
  (S.χ i)⁻¹ * P W v i.1 i.2.2 ξ

def sampling (t : Tree) (v : ℕ → ℝ) :=
  schemeOfGrid t.n t.pos t.grid (fun _ => rfl) (fun ℓ => a * v ℓ)

/-- The majorant can be set to zero outside p. Its sum is taken over
the original index set, so different subsets need no reindexing. -/
def Cost {ι : Type*} (k : ℕ) (D : ℝ) (p : ι → Prop) (F : ι → Profile) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ Summable d ∧ (∑' i, d i) ≤ D ∧
    ∀ i, p i → Symbol k (d i) (F i)

/-- E is a common majorant for errors at level ℓ on band k.
The weighted sum permits an exponential loss from the nonlinear term. -/
structure Dominant (n : ℕ → ℕ) (N : ℝ) (W v : ℕ → ℝ)
    (E : ℕ → ℕ → ℝ) (C : ℝ) : Prop where
  positive : 0 ≤ C
  nonneg : ∀ k ℓ, 0 ≤ E k ℓ
  summable : ∀ k, Summable (levelWeight n E k)
  budget : ∀ k, (∑' ℓ, levelWeight n E k ℓ) ≤ C
  cont : Continuous (envelope W v)
  even : ∀ ξ, envelope W v (-ξ) = envelope W v ξ
  pos : ∀ ξ, 0 < envelope W v ξ
  sum : ∀ ξ, HasSum (fun ℓ => ∑ τ : Bool, P W v ℓ τ ξ) 1
  principal : ∀ k ℓ τ, Symbol k (C * N^5 * E k ℓ) (P W v ℓ τ)
  diagonal : ∀ k ℓ τ, Symbol k (C / N^100 * E k ℓ)
    (P W v ℓ τ * (1 - cutoff (levelCut n) ℓ))
  shifted : ∀ k ℓ τ, Symbol k (C / N^100 * E k ℓ) (P W v ℓ τ * shiftCut n ℓ)

/-- All representatives in the last class except its anchor. -/
def other (t : Tree) (i : Node t.n) (m : Site) :=
  t.Last i.1 i.2 m ∧ m ≠ t.grid.anchor i

/-- The two site estimates and the remaining representatives in the class.
A cut at N⁻¹⁴ suffices after the choice of depth in Section 5. -/
structure SiteBounds (t : Tree) (η : Measure Units₅) (J U N : ℝ)
    (W v : ℕ → ℝ) (E : ℕ → ℕ → ℝ) (C : ℝ) : Prop where
  site : ∀ k (i : Node t.n), Symbol k (C * N^5 * E k i.1)
    (T η J U (envelope W v) (sampling t v) i (t.grid.anchor i))
  difference : ∀ k (i : Node t.n), Symbol k (C / N^14 * E k i.1)
    (T η J U (envelope W v) (sampling t v) i (t.grid.anchor i) -
      main W v (sampling t v) i)
  others : ∀ k (i : Node t.n), Cost k (C / N^14 * E k i.1) (other t i)
    (T η J U (envelope W v) (sampling t v) i)

/-- Remaining sites outside every outer class. -/
def Exterior (t : Tree) (η : Measure Units₅) (J U N : ℝ) (B : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ k, Cost k (C * N / dyad k ^ 5) (fun m => owner t m = none) (outside η J U B)

end
end SectionSeven
