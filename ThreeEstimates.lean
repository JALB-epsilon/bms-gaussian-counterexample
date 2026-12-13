import PaperConstruction
import ReturnBridge

/-!
# The three estimates used in Section 2

The differentiability order is chosen explicitly. All constants in the
estimates are uniform in σ, all residues and all positive integers n.
The quantities involving powers of σ have the normalization of the paper.
-/

noncomputable section
namespace AbsoluteMoment.Atomic.Construction

open MeasureTheory Set Filter ReturnBridge
open scoped Real Topology

def order (j : ℕ) : ℝ := 2*(j:ℝ) + 1/2
def alpha (j : ℕ) : ℕ := 4*j+5
def m (j : ℕ) : ℕ := 4*j+6
def extra (j : ℕ) : ℕ := 6*j+10
def smooth (j : ℕ) : ℕ := m j + extra j
def exponent (j : ℕ) : ℝ := 2 + order j / 2
def kappa (j : ℕ) (cD σ : ℝ) := cD / (4*π^2*σ^2*(amplitude σ)^(order j))
def small (j : ℕ) (σ : ℝ) := (amplitude σ)^(exponent j) / σ^2
def delta (σ : ℝ) := 1 / σ^4
def rad (y : ℝ) := 1 + |y|

lemma order_pos (j : ℕ) : 0 < order j := by unfold order; positivity
lemma exponent_pos (j : ℕ) : 0 < exponent j := by
  have := order_pos j
  unfold exponent
  positivity

lemma smooth_large (j : ℕ) : (alpha j : ℝ) + 3 + 2*(exponent j + order j) < smooth j := by
  unfold smooth m extra alpha exponent order
  push_cast
  linarith

lemma extra_large (j : ℕ) : exponent j + order j < (extra j : ℝ) / 2 := by
  unfold extra exponent order
  push_cast
  linarith

/-- The multiplier condition on the window. -/
def Multiplier (B : ℕ) (W C : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ B f (Icc (-W) W) ∧
    ∀ k ≤ B, ∀ w ∈ Icc (-W) W, |iteratedDerivWithin k f (Icc (-W) W) w| ≤ C

/-- Lemma 2.1 including the bound relative to each residue mass. -/
structure ReturnEstimates (j : ℕ) (cD C₀ C₁ σ : ℝ)
    (ν : ℝ → FiveResidue → ℝ) (M : FiveResidue → ℝ → ℝ) : Prop where
  data : ResidueData ν
  nonreal : ∃ q, (residueTransform ν q 0).im ≠ 0
  estimate : ∀ n : ℕ, 0 < n → ∀ v : ℝ, |v| ≤ window σ / σ →
    ‖symReturn (residueTransform ν) n v - (powerReturn cD (amplitude σ) (order j) n : ℂ)‖ ≤
      C₀ * Real.exp (-(amplitude σ)*n/8)
  ratio : ∀ u w, |w| ≤ window σ →
    ν (w/σ) u / ν 0 u = 1 + small j σ * w^2 * M u w
  regular : ∀ u, Multiplier (smooth j) (window σ) C₁ (M u)

/-- Lemma 2.2. The upper bounds are the cases m(w)=1, ℓ=0 and
an arbitrary bounded multiplier with ℓ=2. -/
structure CentralEstimates (j : ℕ) (cD c C σ : ℝ) (Φ : ℝ → ℝ) : Prop where
  continuous : Continuous Φ
  origin : Φ 0 = 1
  even : ∀ w, Φ (-w) = Φ w
  unit : ∀ w, |Φ w| ≤ 1
  support : ∀ w, window σ < |w| → Φ w = 0
  germ : (fun w => Φ w - Real.exp (-w^2/2)) =O[𝓝 0] (fun w : ℝ => |w|^(alpha j))
  equation : ∀ n : ℕ, 0 < n → |(∫ w, centralKernel Φ n w) +
    kappa j cD σ * (n : ℝ)^(-order j) * (∫ w, Φ w ^ n)| ≤ 1 / σ^(25*n)
  lower : ∀ y : ℝ, c * (Real.exp (-y^2/2) + kappa j cD σ / rad y ^ m j) ≤
    (inverseRow (fun w => (Φ w : ℂ)) y).re
  upper : ∀ y : ℝ, ‖inverseRow (fun w => (Φ w : ℂ)) y‖ ≤
    C * (1 / rad y ^ smooth j + kappa j cD σ / rad y ^ m j)
  multiplier : ∀ C₁ : ℝ, 0 < C₁ → ∀ f, Multiplier (smooth j) (window σ) C₁ f →
    ∀ y : ℝ, ‖inverseRow (modulatedProfile Φ f) y‖ ≤
      C₁ * C * (1 / rad y ^ smooth j + kappa j cD σ / rad y ^ (m j + 2))

/-- Lemma 2.3 in the form used after integration by parts. The same
function G must realize the whole specified real sequence. -/
structure SideEstimates (B : ℕ) (C σ : ℝ) (z : ℤ → ℂ) (r : ℕ → ℝ) (G : ℝ → ℂ) : Prop where
  continuous : Continuous G
  support : ∀ w, 1 < |w| → G w = 0
  decay : ∀ y, ‖inverseRow G y‖ ≤ C / rad y ^ B
  equation : ∀ n : ℕ, 0 < n →
    (∫ w in (-1:ℝ)..1, sideKernel σ (delta σ) G z n w).re = r n

def ReturnsLemma (j : ℕ) : Prop :=
  ∃ cD C₀ C₁ : ℝ, 0 < cD ∧ 0 ≤ C₀ ∧ 0 < C₁ ∧
    ∀ᶠ σ in atTop, ∃ ν M, ReturnEstimates j cD C₀ C₁ σ ν M

def CentralLemma (j : ℕ) : Prop :=
  ∀ cD : ℝ, 0 < cD → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ σ in atTop, ∃ Φ, CentralEstimates j cD c C σ Φ

def SideLemma (B : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ σ in atTop, ∀ z : ℤ → ℂ, z 0 = 1 →
    (∀ q, ‖z q‖ ≤ 1) → ∀ r : ℕ → ℝ, (∀ n : ℕ, 0 < n → |r n| ≤ 1 / σ^(9*n)) →
    ∃ G, SideEstimates B C σ z r G

end AbsoluteMoment.Atomic.Construction

