import NineNormal

/-!
# Scaled derivatives from a complex neighborhood

On every dyadic band the affine frequency s is separated from zero
on each disk of radius K/64 about a real frequency. Cauchy's estimate
on these disks bounds four real derivatives after scaling by K.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open AtomicMellin (Sites Units₅ step step_pos padicZ reflect rho)
open ContinuousMellin (Site Samples)
open Metric
open scoped AtomicMellin
open AtomicMellin (siteWeight displacement base_five_bound padicZ_lower_bound)
open ContinuousMellin (attenuation offset cellWeight relError s twist Q siteSymbol frequencySum)


namespace ComplexBand

def rate (w : ℂ) : ℂ := -(SectionSeven.a:ℂ) + (2*π:ℝ) * Complex.I * w
def domain := {w : ℂ | rate w ≠ 0}
def trace (f : ℂ → ℂ) (x : ℝ) := f x
def loss : ℝ := 24*64^4

theorem loss_pos : 0 < loss := by unfold loss;norm_num

theorem rate_real {J : ℝ} (hJ : 0 < J) (x : ℝ) :
    rate x = s J (step 5 J) x := by
  unfold rate SectionSeven.a s step
  rw [mul_div_cancel₀ _ hJ.ne']
  push_cast
  ring

theorem rate_diff : Differentiable ℂ rate := by
  unfold rate
  fun_prop

theorem domain_open : IsOpen domain := isOpen_ne_fun rate_diff.continuous continuous_const

theorem domain_real (x : ℝ) : (x:ℂ) ∈ domain := by
  change rate x ≠ 0
  rw [rate_real zero_lt_one]
  exact s_ne zero_lt_one _

theorem a_range : 1 ≤ SectionSeven.a ∧ SectionSeven.a ≤ 8 := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5⁻¹)
  rw [Real.log_inv] at h2
  unfold SectionSeven.a
  constructor <;> linarith

theorem rate_lower {x : ℝ} {k : ℕ} (hx : x ∈ Window k) : dyad k ≤ ‖rate x‖ := by
  rcases hx.2 with hk|hk
  · subst k
    apply le_trans _ (Complex.abs_re_le_norm _)
    simpa [rate,dyad,abs_of_nonneg (zero_le_one.trans a_range.1)] using a_range.1
  · apply le_trans _ (Complex.abs_im_le_norm _)
    simp only [rate,Complex.add_im,Complex.neg_im,Complex.ofReal_im,Complex.mul_im,
      Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,neg_zero,mul_zero,
      mul_one,add_zero,zero_add,sub_zero]
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π)]
    nlinarith [dyad_pos k,Real.pi_gt_three]

theorem rate_upper {x : ℝ} {k : ℕ} (hx : x ∈ Window k) : ‖rate x‖ ≤ 24*dyad k := by
  unfold rate
  apply (norm_add_le _ _).trans
  rw [norm_neg,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans a_range.1),
    abs_of_pos (by positivity : (0:ℝ)<2*π)]
  nlinarith [dyad_one k,hx.1,a_range.2,Real.pi_lt_four,abs_nonneg x]

theorem rate_difference (w z : ℂ) : ‖rate w-rate z‖ ≤ 8 * dist w z := by
  unfold rate
  rw [add_sub_add_left_eq_sub,←mul_sub,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<2*π),
    dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (norm_nonneg _)

theorem rate_disk {x : ℝ} {k : ℕ} (hx : x ∈ Window k) {w : ℂ}
    (hw : w ∈ closedBall (x:ℂ) (dyad k/64)) :
    dyad k/2 ≤ ‖rate w‖ ∧ ‖rate w‖ ≤ 32*dyad k := by
  have h := (rate_difference w x).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) (by norm_num))
  have h1 := norm_sub_norm_le (rate w) (rate x)
  have h2 := norm_sub_norm_le (rate x) (rate w)
  rw [norm_sub_rev] at h2
  constructor <;> linarith [rate_lower hx,rate_upper hx,dyad_pos k]

theorem disk_domain {x : ℝ} {k : ℕ} (hx : x ∈ Window k) :
    closedBall (x:ℂ) (dyad k/64) ⊆ domain :=
  fun _ hw => norm_pos_iff.mp (lt_of_lt_of_le (half_pos (dyad_pos _)) (rate_disk hx hw).1)

theorem real_derivative {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f domain)
    (i : ℕ) (x : ℝ) : iteratedDeriv i (trace f) x = iteratedDeriv i f x := by
  induction i generalizing f with
  | zero => simp [trace]
  | succ i ih =>
    have he : deriv (trace f) = trace (deriv f) := by
      funext y
      exact (hf.differentiableAt
        (domain_open.mem_nhds (domain_real y))).hasDerivAt.comp_ofReal.deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',he,ih (hf.deriv domain_open)]

/-- The radius rescales with the frequency. Its reciprocal cancels
each derivative weight in the symbol seminorm. -/
theorem symbol {f : ℂ → ℂ} {k : ℕ} {D : ℝ} (hf : DifferentiableOn ℂ f domain)
    (hD : 0 ≤ D)
    (hb : ∀ x ∈ Window k, ∀ w ∈ closedBall (x:ℂ) (dyad k/64), ‖f w‖ ≤ D) :
    Symbol k (loss*D) (trace f) := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    have hc := (hf.contDiffOn (n:=4) domain_open).contDiffAt
      (domain_open.mem_nhds (domain_real x))
    have hr : ContDiffAt ℝ 4 f (x:ℂ) :=
      @ContDiffAt.restrict_scalars ℝ _ ℂ _ _ ℂ _ _ f x 4 ℂ _ _ _
        IsScalarTower.right _ IsScalarTower.right hc
    exact hr.comp x Complex.ofRealCLM.contDiff.contDiffAt
  intro x hx i hi
  have hk := dyad_pos k
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i
    (by positivity : 0 < dyad k/64)
    (hf.mono (closure_ball_subset_closedBall.trans (disk_domain hx))).diffContOnCl
    (fun w hw => hb x hx w (sphere_subset_closedBall hw))
  rw [real_derivative hf]
  apply (mul_le_mul_of_nonneg_left ht (pow_nonneg hk.le _)).trans
  have ha : (i.factorial:ℝ) ≤ 24 := by
    exact_mod_cast (Nat.factorial_le hi)
  calc
    _ = (i.factorial:ℝ)*64^i*D := by rw [div_pow];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul ha
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity) (by norm_num)) hD

#print axioms symbol
end ComplexBand
end
end SectionNine
