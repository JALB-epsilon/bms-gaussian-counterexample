import EnvelopeDominant
import SiteSymbolIdentity
import SevenCost

/-!
# Residual displacements away from the anchor

Within a last class we factor out the branch in the direction of the
frequency. Only a small part of the remaining imaginary displacement
can make the exponential grow. The other sign supplies a damping
factor, which will absorb powers of the scaled derivative.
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


def offResidual (S : Scale) (s : S.Signs) (J : ℝ) (δ : S.Shift)
    (ℓ : ℕ) (i : (S.tree s).Label ℓ) (m : Sites 5) (ξ : ℝ) :=
  SiteFactor.residual S s J δ ℓ i.1 (orientation ξ) m

def damping (z : ℂ) (ξ : ℝ) := max 0 (2*π*ξ*z.im)

def allowanceAt (S : Scale) (ℓ : ℕ) (m : Sites 5) :=
  40/(S.n ℓ:ℝ) + S.exceptionAllowance ℓ m

lemma damping_nonneg (z : ℂ) (ξ : ℝ) : 0 ≤ damping z ξ := le_max_left _ _

lemma allowanceAt_nonneg (S : Scale) (ℓ : ℕ) (m : Sites 5) : 0 ≤ S.allowanceAt ℓ m := by
  have := S.inc_pos ℓ
  rw [allowanceAt,exceptionAllowance]
  split_ifs <;> positivity

lemma allowanceAt_scaled (hS : S.Ready) (k ℓ : ℕ) (m : Sites 5) :
    dyad k * S.allowanceAt ℓ m ≤ 44 * (S.N:ℝ)^2 * X S.n k ℓ := by
  have hn := S.real_pos
  have hp : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos _)
  have hx := S.X_pos k ℓ
  have hi := S.inc_pos ℓ
  have hl : S.loss ℓ ≤ (S.N:ℝ)^2 :=
    (hS.loss_le ℓ).trans ((S.rpow_mono (v := 2) (by norm_num)).trans_eq (Real.rpow_two _))
  have he : S.exceptionAllowance ℓ m ≤ S.increment (ℓ+1)/8 := by
    rw [exceptionAllowance]; split_ifs <;> linarith
  have hq : S.increment (ℓ+1) * (S.n ℓ:ℝ) ≤ 32*(S.N:ℝ)^2 := by
    rw [S.inc_eq]
    exact mul_le_mul ((div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
      hl (S.loss_pos _).le (by norm_num)
  have hA : S.allowanceAt ℓ m * (S.n ℓ:ℝ) ≤ 44 * (S.N:ℝ)^2 := by
    rw [allowanceAt,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith [mul_le_mul_of_nonneg_right he hp.le,one_le_pow₀ S.N_one (n:=2)]
  have hL := mul_le_mul_of_nonneg_right hA hx.le
  rw [←S.X_mul_n k ℓ]
  linarith

include h hs

lemma residual_real_bounds (hm : (S.tree s).Last ℓ i m) (ξ : ℝ) :
    -41 ≤ (S.offResidual s J δ ℓ i m ξ).re ∧
      |(S.offResidual s J δ ℓ i m ξ).re| ≤ 41 + S.N := by
  have hr := h.other_re_early hs hm
  have hx := S.x_nonneg ℓ i.1
  have hx' := S.x_lt ℓ i.1
  have hu : -S.U ≤ (S.N:ℝ) :=
    h.schedule.U_le.trans ((S.rpow_mono (v := 1) (by norm_num)).trans_eq (Real.rpow_one _))
  rw [offResidual,SiteFactor.residual_re]
  have hn := S.real_pos
  exact ⟨by linarith, abs_le.mpr ⟨by linarith,by linarith⟩⟩

lemma residual_real_scaled (hm : (S.tree s).Last ℓ i m) (k : ℕ) (ξ : ℝ) :
    dyad k * |(S.offResidual s J δ ℓ i m ξ).re| ≤
      200 * (S.N:ℝ)^2 * X S.n k ℓ := by
  have hn := S.real_pos
  have hK := dyad_pos k
  have hx := S.X_pos k ℓ
  have hm' : |(S.offResidual s J δ ℓ i m ξ).re| * (S.n ℓ:ℝ) ≤ 200*(S.N:ℝ)^2 := by
    rcases le_or_gt ℓ 2 with hℓ|hℓ
    · have hr := (residual_real_bounds h hs hm ξ).2
      have hl : (S.n ℓ:ℝ) ≤ 4*S.N := by exact_mod_cast S.n_early hℓ
      refine (mul_le_mul hr hl (by positivity) (by positivity)).trans ?_
      nlinarith [S.real_large]
    · rw [offResidual,SiteFactor.residual_re]
      have hp := Nat.cast_pos (α := ℝ) |>.mpr (S.n_pos ℓ)
      have he := (le_div_iff₀ hp).mp (h.other_re_late hs hm hℓ)
      nlinarith [S.real_large]
  rw [←S.X_mul_n k ℓ]
  linarith [mul_le_mul_of_nonneg_right hm' hx.le]

lemma residual_im_lower (hm : (S.tree s).Last ℓ i m) (ξ : ℝ) :
    -(|ξ| * S.allowanceAt ℓ m) ≤ ξ * (S.offResidual s J δ ℓ i m ξ).im := by
  rw [offResidual,SiteFactor.residual_im,mul_add,
    ←mul_assoc ξ (SectionNine.sign _),mul_comm ξ (SectionNine.sign _),orientation_eq]
  have hb := mul_le_mul_of_nonneg_left (h.other_im hs hm) (abs_nonneg ξ)
  have hx := neg_abs_le (ξ * (S.displacementAt s J δ m).im)
  rw [abs_mul] at hx
  unfold allowanceAt
  linarith

lemma residual_im_bound (hm : (S.tree s).Last ℓ i m) (ξ : ℝ) :
    |(S.offResidual s J δ ℓ i m ξ).im| ≤ 2*S.N + S.allowanceAt ℓ m := by
  have hv : S.v ℓ ≤ S.N := (h.schedule.v_le ℓ).trans
    ((S.rpow_mono (v := 1) (by norm_num)).trans_eq (Real.rpow_one _))
  have hv' := S.v_pos ℓ
  rw [offResidual,SiteFactor.residual_im]
  have hs' : |SectionNine.sign (orientation ξ)| = 1 := by
    cases orientation ξ <;> simp [SectionNine.sign]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,hs',one_mul,abs_of_pos hv']
  unfold allowanceAt
  linarith [h.other_im hs hm]


omit h hs in
lemma damping_ge (z : ℂ) (ξ : ℝ) : ξ*z.im ≤ damping z ξ := by
  rcases le_total (ξ*z.im) 0 with h|h
  · exact h.trans (damping_nonneg _ _)
  apply le_trans _ (le_max_right _ _)
  linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le h]

lemma residual_im_scaled (hm : (S.tree s).Last ℓ i m) (hξ : ξ ∈ Window k) :
    dyad k * |(S.offResidual s J δ ℓ i m ξ).im| ≤
      2*S.N + 176*(S.N:ℝ)^2 * X S.n k ℓ + 2*damping (S.offResidual s J δ ℓ i m ξ) ξ := by
  let z := S.offResidual s J δ ℓ i m ξ
  have hu := damping_nonneg z ξ
  have ha := S.allowanceAt_nonneg ℓ m
  have hb := allowanceAt_scaled h.schedule k ℓ m
  have hn := S.real_pos
  have hx := S.X_pos k ℓ
  change dyad k * |z.im| ≤ 2*S.N + 176*(S.N:ℝ)^2 * X S.n k ℓ + 2*damping z ξ
  rcases hξ.2 with h0|hk
  · subst k
    rw [dyad,pow_zero,one_mul] at hb ⊢
    have hc : |z.im| ≤ 2*S.N + S.allowanceAt ℓ m := residual_im_bound h hs hm ξ
    linarith [mul_nonneg (sq_nonneg (S.N:ℝ)) hx.le]
  have hl : -(|ξ| * S.allowanceAt ℓ m) ≤ ξ * z.im := residual_im_lower h hs hm ξ
  have h1 : |ξ| * |z.im| ≤ |ξ| * S.allowanceAt ℓ m + damping z ξ := by
    rw [←abs_mul,abs_le]
    constructor <;> linarith [damping_ge z ξ,mul_nonneg (abs_nonneg ξ) ha]
  have h2 := mul_le_mul_of_nonneg_right hk (abs_nonneg z.im)
  have h3 := mul_le_mul_of_nonneg_right hξ.1 ha
  linarith

lemma residual_norm_scaled (hm : (S.tree s).Last ℓ i m) (hξ : ξ ∈ Window k) :
    1 + dyad k * ‖S.offResidual s J δ ℓ i m ξ‖ ≤
      400 * (S.N:ℝ)^2 * (1+X S.n k ℓ) * (1+damping (S.offResidual s J δ ℓ i m ξ) ξ) := by
  let z := S.offResidual s J δ ℓ i m ξ
  have hu := damping_nonneg z ξ
  have hn := S.real_large
  have hx := S.X_pos k ℓ
  have hn2 : 1 ≤ (S.N:ℝ)^2 := one_le_pow₀ S.N_one
  have h1 := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im z) (dyad_pos k).le
  have h2 := residual_real_scaled h hs hm k ξ
  have h3 := residual_im_scaled h hs hm hξ
  have h4 := mul_le_mul_of_nonneg_right hn2 hu
  have h5 := mul_nonneg (mul_nonneg (sq_nonneg (S.N:ℝ)) hx.le) hu
  have h6 := mul_nonneg (sq_nonneg (S.N:ℝ)) hx.le
  unfold z at *
  nlinarith only [h1,h2,h3,h4,h5,h6,hu,hn,hn2]

lemma residual_exp (hm : (S.tree s).Last ℓ i m) (hξ : ξ ∈ Window k) :
    (affine ξ * S.offResidual s J δ ℓ i m ξ).re ≤
      41*a + 640*X S.n k ℓ + 2*π*|ξ| * S.exceptionAllowance ℓ m -
        damping (S.offResidual s J δ ℓ i m ξ) ξ := by
  let z := S.offResidual s J δ ℓ i m ξ
  have hr : -41 ≤ z.re := (residual_real_bounds h hs hm ξ).1
  have hA : 0 < a := by unfold a; linarith [log_five_lower]
  have hx := S.X_pos k ℓ
  have he : 2*π*|ξ| * (40/(S.n ℓ:ℝ)) ≤ 640*X S.n k ℓ := by
    calc
      _ ≤ 2 * 4 * (2 * dyad k) * (40/(S.n ℓ:ℝ)) := by
        have h4 := Real.pi_lt_four.le
        have ht := hξ.1
        gcongr
      _ = _ := by rw [X]; ring
  have hl : -(|ξ| * S.allowanceAt ℓ m) ≤ ξ * z.im := residual_im_lower h hs hm ξ
  have hu : damping z ξ - 2*π*ξ*z.im ≤ 2*π*|ξ| * S.allowanceAt ℓ m := by
    rw [damping,sub_le_iff_le_add,max_le_iff]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hl Real.pi_pos.le],
      le_add_of_nonneg_left (by have := S.allowanceAt_nonneg ℓ m; positivity)⟩
  rw [affine_re]
  unfold allowanceAt at hu
  unfold z at *
  linarith [mul_le_mul_of_nonneg_left hr hA.le]

end SectionFive.Scale
