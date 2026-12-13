import ReturnLaw
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Removing the quadratic zero of the analytic correction -/
open Set Real Complex Filter MeasureTheory Metric
open AbsoluteMoment.Atomic AbsoluteMoment.Atomic.Construction
open FiveConvolution PoissonLaw WeightedPerturbation ReturnBridge ReturnLaw
open AtomicMellin (Units₅ Sites padicZ rho)
open ContinuousMellin (Samples adjustedRate)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace BetaBridge
local notation "H" => FiveResidue

/-- The unnormalized masses and Fourier equations of the power-law lemma. -/
structure Raw (η : Measure Units₅) (J : ℝ) (D : ℂ → Samples) (β : ℂ → Row) (r C : ℝ) : Prop where
  radius : 0 < r
  constant : 0 < C
  diff : ∀ x, DifferentiableOn ℂ (fun z => β z x) (ball 0 r)
  bound : ∀ z ∈ ball (0:ℂ) r, ∀ x, ‖β z x‖ ≤ C * ‖z‖^2 * P J x
  real : ∀ z : ℝ, (z:ℂ) ∈ ball (0:ℂ) r → RealRow (β z)
  even : ∀ z ∈ ball (0:ℂ) r, β (-z) = β z
  zero : ∀ z ∈ ball (0:ℂ) r, ∑' x, β z x = 0
  formula : ∀ z ∈ ball (0:ℂ) r, ∀ (g : ℕ) (m : Sites 5),
    fourier (β z) (5^g * m.val) =
      (↑(rho 5 J ^ g):ℂ) * (adjustedRate η J (D z) g m - padicZ η J m)

def quotientAt (β : ℂ → Row) (x : H) (z : ℂ) := β z x / z^2

def normalized (β : ℂ → Row) (z : ℂ) (x : H) : ℂ :=
  Function.update (quotientAt β x) 0 (limUnder (𝓝[≠] 0) (quotientAt β x)) z

variable {η : Measure Units₅} {J r C : ℝ} {D : ℂ → Samples} {β : ℂ → Row}

lemma normalized_of_ne (β : ℂ → Row) {z : ℂ} (hz : z ≠ 0) (x : H) :
    normalized β z x = β z x / z^2 :=
  Function.update_of_ne hz _ _

variable (h : Raw η J D β r C)
include h

lemma Raw.at_zero (x : H) : β 0 x = 0 := by
  simpa using h.bound 0 (mem_ball_self h.radius) x

lemma Raw.norm_bound {z : ℂ} (hz : z ∈ ball (0:ℂ) r) (hne : z ≠ 0) (x : H) :
    ‖quotientAt β x z‖ ≤ C * P J x := by
  rw [quotientAt, norm_div, norm_pow, div_le_iff₀ (by positivity), mul_right_comm]
  exact h.bound z hz x

theorem Raw.normalized_diff (x : H) :
    DifferentiableOn ℂ (fun z => normalized β z x) (ball 0 r) := by
  refine Complex.differentiableOn_update_limUnder_of_bddAbove
    (f := quotientAt β x) (ball_mem_nhds (0:ℂ) h.radius) ?_ ?_
  · exact ((h.diff x).mono diff_subset).div (differentiableOn_id.pow 2)
      (fun _ hz => pow_ne_zero _ hz.2)
  refine ⟨C * P J x, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h.norm_bound hz.1 hz.2 x

theorem Raw.normalized_bound (z : ℂ) (hz : z ∈ ball (0:ℂ) r) (x : H) :
    ‖normalized β z x‖ ≤ C * P J x := by
  rcases eq_or_ne z 0 with rfl|hne
  · have hc := (h.normalized_diff x).continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
    refine le_of_tendsto (hc.norm.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)]
      with w hw hw'
    rw [normalized_of_ne β hw]
    exact h.norm_bound hw' hw x
  rw [normalized_of_ne β hne]
  exact h.norm_bound hz hne x

theorem Raw.normalized_even (z : ℂ) (hz : z ∈ ball (0:ℂ) r) :
    normalized β (-z) = normalized β z := by
  rcases eq_or_ne z 0 with rfl|hne
  · rw [neg_zero]
  funext x
  rw [normalized_of_ne β (neg_ne_zero.mpr hne), normalized_of_ne β hne, h.even z hz, neg_sq]

lemma Raw.real_ne {w : ℝ} (hw : (w:ℂ) ∈ ball (0:ℂ) r) (h0 : w ≠ 0) :
    RealRow (normalized β w) := by
  intro x
  rw [normalized_of_ne β (Complex.ofReal_ne_zero.mpr h0), map_div₀, map_pow, Complex.conj_ofReal,
    h.real w hw x]

theorem Raw.normalized_real (w : ℝ) (hw : (w:ℂ) ∈ ball (0:ℂ) r) :
    RealRow (normalized β w) := by
  rcases eq_or_ne w 0 with rfl|h0
  · intro x
    have hc : Tendsto (fun t : ℝ => normalized β t x) (𝓝[≠] 0) (𝓝 (normalized β (↑(0:ℝ)) x)) :=
      ((h.normalized_diff x).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hw)).tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
    refine tendsto_nhds_unique (Complex.continuous_conj.continuousAt.tendsto.comp hc)
      (hc.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hw))]
      with t ht htr
    exact (h.real_ne htr ht x).symm
  exact h.real_ne hw h0

lemma Raw.product (z : ℂ) (x : H) : z^2 * normalized β z x = β z x := by
  rcases eq_or_ne z 0 with rfl | hn
  · simp [h.at_zero]
  rw [normalized_of_ne β hn, mul_div_cancel₀ _ (pow_ne_zero _ hn)]

theorem Raw.fourier (z : ℂ) (q : ℤ) :
    z^2 * fourier (normalized β z) q = fourier (β z) q := by
  unfold WeightedPerturbation.fourier
  rw [← tsum_mul_left]
  exact tsum_congr fun x => by rw [mul_left_comm, h.product]

theorem Raw.toBeta : Beta η J D (normalized β) r C := by
  refine ⟨h.radius,h.constant,h.normalized_diff,h.normalized_bound,h.normalized_real,
    h.normalized_even,?_,?_⟩
  · intro z hz
    rw [h.fourier, WeightedPerturbation.fourier_zero, h.zero z hz]
  intro z hz g m
  rw [h.fourier, h.formula z hz g m]

omit h

theorem returns_of_raw [IsProbabilityMeasure η] {j : ℕ} {lam K U lo hi : ℝ} {B : ℝ → ℝ}
    (hp : PowerData η (order j) lam K U B D) (hl : 0 < lam)
    (hm : ∃ m, (padicZ η (order j) m).im ≠ 0) (hcyl : CylinderBounds η lo hi)
    (hβ : Raw η (order j) D β r C) : ReturnsLemma j :=
  ReturnLaw.returns hp hl hm hcyl hβ.toBeta

#print axioms Raw.normalized_diff
#print axioms Raw.toBeta
#print axioms returns_of_raw
end BetaBridge
