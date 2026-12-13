import CentralLevels
import ThreeEstimates

/-!
# Parameters and the central residual bound

For every j ≥ 1 and cD > 0 there is a single analytic branch D.
For all sufficiently large σ the resulting profile satisfies the
window, germ and simultaneous central error estimates of Lemma 2.2.
This file separates the estimates used in frequency space from the
bounds on the inverse Fourier transform.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open Construction ReturnBridge


def power (j : ℕ) := 4*j+3

def height (σ : ℝ) : ℝ := 64*Real.log σ

def center (j : ℕ) (D : ℝ → ℝ) (cD σ : ℝ) :=
  profile (order j) D (kappa j cD σ) (height σ)

lemma power_eq (j : ℕ) : (power j:ℝ) = 2 * (order j + 1) := by
  unfold power order
  push_cast
  ring

lemma height_window (σ : ℝ) : 2*√(height σ) = window σ := by
  rw [height, window, Real.sqrt_mul (by norm_num)]
  norm_num
  ring

variable {j : ℕ} {D : ℝ → ℝ} {R cD σ : ℝ}

lemma kappa_positive (j : ℕ) (hcD : 0 < cD) (hσ : 1 < σ) :
    0 < kappa j cD σ := by
  have := Real.log_pos hσ
  have : 0 < σ := zero_lt_one.trans hσ
  unfold kappa amplitude
  positivity

lemma kappa_upper (j : ℕ) (hcD : 0 < cD) (hσ : 1 < σ) :
    kappa j cD σ * (2*height σ)^(order j + 1) ≤ (32*cD/π^2) / σ := by
  have hs := zero_lt_one.trans hσ
  have hL := Real.log_pos hσ
  have hT : 0 < 2*height σ := by unfold height; positivity
  have hA : 2*height σ ≤ amplitude σ := by unfold height amplitude; linarith
  have hA' := Real.rpow_le_rpow hT.le hA (order_pos j).le
  have hk := kappa_positive j hcD hσ
  have hm : 0 < amplitude σ := hT.trans_le hA
  have hσ' : 2*height σ ≤ 128*σ := by
    unfold height
    linarith [Real.log_le_self hs.le]
  rw [Real.rpow_add_one hT.ne']
  calc
    _ ≤ kappa j cD σ * ((amplitude σ)^(order j) * (128*σ)) := by gcongr
    _ = _ := by unfold kappa; field_simp; ring

theorem eventual_data (h : Branch (order j) (power j) D R) (hcD : 0 < cD) :
    ∀ᶠ σ in atTop, Data (order j) (power j) D R (kappa j cD σ) (height σ) ∧
      kappa j cD σ * (2*√(height σ)) ≤ 1 ∧ 1 < σ ∧ 4*(2^(order j)+1) ≤ σ^3 := by
  have ht : Tendsto (fun σ : ℝ => (32*cD/π^2)/σ) atTop (𝓝 0) := by
    have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (32*cD/π^2)
    rw [mul_zero] at ht
    simpa only [div_eq_mul_inv] using ht
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (1:ℝ)), ht.eventually (gt_mem_nhds (lt_min h.pos zero_lt_one)),
      eventually_ge_atTop (4*(2^(order j)+1))] with σ hs hL hR hs'
  have ht' : 2 ≤ height σ := by unfold height; linarith
  have hk := kappa_positive j hcD hs
  have h0 := lt_min_iff.mp ((kappa_upper j hcD hs).trans_lt hR)
  refine ⟨⟨h,power_eq j,hk,ht',h0.1⟩,?_,hs,hs'.trans (le_self_pow₀ hs.le (by norm_num))⟩
  apply le_trans _ h0.2.le
  apply mul_le_mul_of_nonneg_left _ hk.le
  have hp : 1 ≤ 2*height σ := by linarith
  have hh : √(height σ) ≤ height σ := by
    nlinarith [Real.sq_sqrt (show 0 ≤ height σ by linarith)]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
    ((Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hp (by linarith [order_pos j])))

/-- All conclusions of the central lemma before Fourier inversion. -/
structure Core (j : ℕ) (cD σ : ℝ) (Φ : ℝ → ℝ) : Prop where
  continuous : Continuous Φ
  origin : Φ 0 = 1
  even : ∀ w, Φ (-w) = Φ w
  nonneg : ∀ w, 0 ≤ Φ w
  unit : ∀ w, |Φ w| ≤ 1
  support : ∀ w, window σ < |w| → Φ w = 0
  germ : (fun w => Φ w - Real.exp (-w^2/2)) =O[𝓝 0] (fun w : ℝ => |w|^(alpha j))
  equation : ∀ n : ℕ, 0 < n → |(∫ w, centralKernel Φ n w) +
    kappa j cD σ * (n : ℝ)^(-order j) * (∫ w, Φ w ^ n)| ≤ 1 / σ^(25*n)

theorem eventual_core (h : Branch (order j) (power j) D R) (hcD : 0 < cD) :
    ∀ᶠ σ in atTop, Core j cD σ (center j D cD σ) := by
  filter_upwards [eventual_data h hcD] with σ hσ
  obtain ⟨hd,hk,hs,hC⟩ := hσ
  refine ⟨hd.continuous,hd.origin,profile_even _ _ _ _,fun _ => profileY_nonneg _ _ _ _ _,
    hd.unit,fun w hw => hd.support ((height_window σ).trans_le hw.le),hd.germ,
    hd.equation rfl hk hs.le hC⟩

/-- Construct the central profile for each sufficiently large scale. One profile
meets every integer observation up to the stated residual. -/
theorem central_equation (hj : 1 ≤ j) :
    ∃ D R, Branch (order j) (power j) D R ∧ ∀ cD : ℝ, 0 < cD →
      ∀ᶠ σ in atTop, Core j cD σ (center j D cD σ) := by
  have hJ : 1 ≤ order j := by
    have : (1:ℝ) ≤ j := by exact_mod_cast hj
    unfold order
    linarith
  obtain ⟨D,R,h⟩ := exists_branch hJ (power j)
  exact ⟨D,R,h, fun _ => eventual_core h⟩

#print axioms central_equation

end AbsoluteMoment.Atomic.Central
