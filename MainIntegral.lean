import RescaleIntervals

/-!
# The main integral from the scaled central and return equations

The central integral contributes σU. The other cells contribute
(DQ + E)/(4π²σ), with E bounded uniformly in the time index.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section

namespace AbsoluteMoment.Atomic

def powerReturn (c A J : ℝ) (n : ℕ) : ℝ := c * (A*n)^(-J)

/-- The error, its normalization and the leading cancellation use the same
value of σ and the same profiles for every n. The symbols c, A and J
give the leading term c(An)⁻ᴶ of the return sum. -/
theorem main_integral_scaled {σ W C₀ C A c J : ℝ} {α n : ℕ} (hn : 0 < n)
    (hσ : 1 < σ) (hA : A = 1000 * Real.log σ)
    (hW0 : 0 ≤ W) (hW : W ≤ σ) (hC₀ : 0 ≤ C₀) (hC : 2*C₀ ≤ C) (hα : 2 ≤ α)
    (Φ : ℝ → ℝ) (z : ℤ → ℝ → ℂ) (f : ℝ → ℂ)
    (hΦ : Continuous Φ) (hΦle : ∀ w, |Φ w| ≤ 1)
    (hΦzero : ∀ w, W < |w| → Φ w = 0)
    (ht : (fun w => Φ w - Real.exp (-w^2/2)) =O[𝓝 0] (fun w : ℝ => |w|^α))
    (hzc : ∀ q, Continuous (z q)) (hz0 : ∀ v, z 0 v = 1)
    (hz : ∀ q v, ‖z q v‖ ≤ 1) (hc : ∀ q v, z (-q) v = conj (z q v))
    (hf : ∀ q : ℤ, ∀ v : ℝ, -π ≤ v → v < π → f (2*π*q+v) = Φ (σ*v) * z q v)
    (hcentral : |(∫ w, centralKernel Φ n w) +
      c / (4*π^2*σ^2*A^J) * (n : ℝ)^(-J) * (∫ w, Φ w ^ n)| ≤ 1 / σ^(25*n))
    (hret : ∀ v : ℝ, |v| ≤ W / σ →
      ‖symReturn z n v - (powerReturn c A J n : ℂ)‖ ≤ C₀ * Real.exp (-A*n/8)) :
    Integrable (defect σ n f) ∧
    (∫ t, defect σ n f t) =
      σ * centralU σ (fun t => Φ (σ*t)) n +
        (powerReturn c A J n * centralQ σ (fun t => Φ (σ*t)) n +
          returnError σ (fun t => Φ (σ*t)) z (powerReturn c A J) n) / (4*π^2*σ) ∧
    |centralU σ (fun t => Φ (σ*t)) n +
      powerReturn c A J n / (4*π^2*σ^2) * centralQ σ (fun t => Φ (σ*t)) n| ≤
        1 / σ^(25*n) ∧
    |returnError σ (fun t => Φ (σ*t)) z (powerReturn c A J) n| ≤
      4 * π^2 * C * W / σ^(125*n) := by
  have hσ0 : 0 < σ := by linarith
  have hA0 : 0 < A := by rw [hA]; exact mul_pos (by norm_num) (Real.log_pos hσ)
  have hs : ∀ v, W / σ < |v| → Φ (σ*v) = 0 := by
    intro v hv
    apply hΦzero
    rw [abs_mul, abs_of_pos hσ0, mul_comm, ← div_lt_iff₀ hσ0]
    exact hv
  have hi := central_integrable_scaled hσ0 Φ n (centralKernel_integrable hα Φ hΦ hΦle ht n)
  have hr : ∀ v : ℝ, |v| ≤ W / σ →
      ‖symReturn z n v - (powerReturn c A J n : ℂ)‖ ≤ C₀ / σ^(125*n) := by
    intro v hv
    refine (hret v hv).trans_eq ?_
    rw [hA, return_exp_scale hσ0, mul_one_div]
  obtain ⟨h₁,h₂,h₃⟩ := return_integral_of_symReturn hn hσ.le hW0 hW hC₀ hC
    (fun t => Φ (σ*t)) z f (powerReturn c A J) (by fun_prop)
    (fun _ => hΦle _) hs hzc hz0 hz hc hf hi hr
  exact ⟨h₁, h₂, central_estimate_scaled hσ0 hA0 c J Φ n hcentral, h₃⟩

#print axioms main_integral_scaled

end AbsoluteMoment.Atomic
