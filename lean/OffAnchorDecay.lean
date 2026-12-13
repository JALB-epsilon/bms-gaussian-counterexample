import OffAnchorResidual

/-!
# Combining damping and the exceptional increment

A large representative at one of the first two levels pays a factor
exp(loss/2). The adjacent peak absorbs the corresponding imaginary
increment. All other representatives pay one. These factors are
independent of the frequency inside the band.
-/

open Set Filter Real
open SectionSeven SectionSeven.SiteFactor SectionNine
open AtomicMellin (Sites)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable {S : Scale} {J : ℝ} {δ : S.Shift} {s : S.Signs}
variable {ℓ k : ℕ} {m : Sites 5} {i : (S.tree s).Label ℓ} {ξ : ℝ}
variable (h : S.DensityInputs J δ) (hs : S.Balanced s)


def surcharge (S : Scale) (ℓ : ℕ) (m : Sites 5) : ℝ :=
  if S.exceptional ℓ m then Real.exp (S.loss ℓ / 2) else 1

lemma surcharge_pos (S : Scale) (ℓ : ℕ) (m : Sites 5) : 0 < S.surcharge ℓ m := by
  unfold surcharge
  split_ifs <;> positivity

theorem surcharge_peak (S : Scale) (ℓ : ℕ) (m : Sites 5) (ξ : ℝ) :
    S.peak ℓ ξ * Real.exp (2*π*|ξ| * S.exceptionAllowance ℓ m) ≤
      S.surcharge ℓ m * Real.sqrt (S.peak ℓ ξ) := by
  rw [surcharge,exceptionAllowance]
  split_ifs
  · have h := S.exceptional_peak ℓ ξ
    rw [Real.exp_neg,inv_mul_eq_div,div_mul_eq_mul_div,
      div_le_iff₀ (Real.exp_pos _)] at h
    simpa only [mul_comm] using h
  · simpa only [mul_zero,Real.exp_zero,mul_one,one_mul] using S.peak_le_sqrt ℓ ξ

def exponentialFactor := 4096 * (400:ℝ)^4 * slopeFactor * Real.exp (41*a)

lemma exponentialFactor_pos : 0 < exponentialFactor := by
  have := slopeFactor_pos
  unfold exponentialFactor
  positivity

def residualFactor := 16 * derivativeFactor * exponentialFactor * budgetFactor 9 640

lemma residualFactor_pos : 0 < residualFactor := by
  have := derivativeFactor_pos
  have := exponentialFactor_pos
  have := budgetFactor_pos 9 640
  unfold residualFactor
  positivity

private lemma scaled_decay {N X u A B v t : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u)
    (hN : A ≤ 400*N^2*(1+X)*(1+u))
    (hB : B ≤ 41*a + 640*X + 2*π*|v| * t - u) :
    4096*A^4 * Real.exp B ≤
      exponentialFactor*N^8*(1+X)^4*Real.exp (640*X)*Real.exp (2*π*|v| * t) := by
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hN 4)
    (by norm_num : (0:ℝ) ≤ 4096)) (Real.exp_le_exp.mpr hB)
      (Real.exp_pos _).le (by positivity)).trans
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_add]
  have h1 := absorb_penalty (by decide : 4 ≤ 4) hu
  let F := 4096*(400:ℝ)^4*Real.exp (41*a) * N^8 * (1+X)^4 *
    Real.exp (640*X) * Real.exp (2*π*|v| * t)
  have hF : 0 ≤ F := by unfold F; positivity
  calc
    _ = F * ((1+u)^4 * Real.exp (-u)) := by unfold F; ring
    _ ≤ F * slopeFactor := mul_le_mul_of_nonneg_left h1 hF
    _ = _ := by unfold F exponentialFactor; ring

include h hs in
theorem residual_scaled_decay (hm : (S.tree s).Last ℓ i m) (hξ : ξ ∈ Window k) :
    ScaledAt k (exponentialFactor*(S.N:ℝ)^8*(1+X S.n k ℓ)^4*Real.exp (640*X S.n k ℓ)*
      Real.exp (2*π*|ξ| * S.exceptionAllowance ℓ m))
      (exponential (S.offResidual s J δ ℓ i m ξ)) ξ := by
  have hd := dyad_pos k
  exact (exponential_scaled _ _ _).mono
    (scaled_decay (by positivity) (damping_nonneg _ _)
      (residual_norm_scaled h hs hm hξ) (residual_exp h hs hm hξ))

lemma surcharge_budget (S : Scale) (m : Sites 5) {k ℓ : ℕ} {ξ : ℝ} (hξ : ξ ∈ Window k) :
    ((1+X S.n k ℓ)^4 * S.peak ℓ ξ) *
      ((1+X S.n k ℓ)^4 * Real.exp (640*X S.n k ℓ) *
        Real.exp (2*π*|ξ| * S.exceptionAllowance ℓ m)) ≤
      S.surcharge ℓ m * (budgetFactor 9 640 * (S.E k ℓ / (1+X S.n k ℓ))) := by
  have hL : (↑(9:ℕ):ℝ)+640+20 ≤ S.loss ℓ := by
    push_cast
    linarith [S.loss_lower ℓ,S.log_large]
  have hx := S.X_pos k ℓ
  have hb : (1+X S.n k ℓ)^8 * Real.exp (640*X S.n k ℓ) * Real.sqrt (S.peak ℓ ξ) ≤
      budgetFactor 9 640 * (S.E k ℓ / (1+X S.n k ℓ)) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (S.peak_budget 9 (by norm_num : (0:ℝ) ≤ 640) hL hξ)
    ring
  have h0 := S.surcharge_pos ℓ m
  have h1 := mul_le_mul_of_nonneg_left (S.surcharge_peak ℓ m ξ)
    (by positivity : 0 ≤ (1+X S.n k ℓ)^8 * Real.exp (640*X S.n k ℓ))
  have h2 := mul_le_mul_of_nonneg_left hb h0.le
  rw [mul_left_comm _ (S.surcharge ℓ m)] at h1
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  ring

include h hs in
theorem residual_product_scaled (hm : (S.tree s).Last ℓ i m) (hξ : ξ ∈ Window k) :
    ScaledAt k (residualFactor*(S.N:ℝ)^13*(S.E k ℓ/(1+X S.n k ℓ))*S.surcharge ℓ m)
      (P S.W S.v ℓ (orientation ξ) * exponential (S.offResidual s J δ ℓ i m ξ)) ξ := by
  apply ((S.P_scaled h.schedule ℓ (orientation ξ) hξ).mul
    (residual_scaled_decay h hs hm hξ)
    (S.P_smooth _ _) (exponential_smooth _)).mono
  have hd := derivativeFactor_pos
  have he := exponentialFactor_pos
  have hb := mul_le_mul_of_nonneg_left (S.surcharge_budget m (ℓ := ℓ) hξ)
    (show 0 ≤ 16 * derivativeFactor * exponentialFactor * (S.N:ℝ)^13 by positivity)
  refine le_trans (le_of_eq ?_) (hb.trans_eq ?_)
  · ring
  · unfold residualFactor
    ring

end SectionFive.Scale
