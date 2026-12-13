import CentralProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Gaussian envelopes for all required derivatives

Differentiating x^k exp(-x²/2) gives the two neighboring powers of x
times the same Gaussian. This controls derivatives by exp(-x²/4).
Products with uniformly smooth factors remain controlled. A second
halving of the Gaussian exponent pays for cutting off its tails.
-/

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate ContDiff
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open Construction ReturnBridge



def weight (k : ℕ) (x : ℝ) := x^k * gauss x

def envelope (x : ℝ) := Real.exp (-(1/8)*x^2)

/-- A common Gaussian envelope for derivatives on the whole real
line. -/
structure Controlled (N : ℕ) (A : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < A
  smooth : ContDiff ℝ N f
  estimate : ∀ n ≤ N, ∀ x, |iteratedDeriv n f x| ≤ A * envelope x

variable {k N : ℕ} {A C : ℝ} {f : ℝ → ℝ}

lemma gauss_smooth : ContDiff ℝ ∞ gauss := by unfold gauss; fun_prop
lemma weight_smooth (k : ℕ) : ContDiff ℝ ∞ (weight k) := by unfold weight gauss; fun_prop

lemma gauss_deriv (x : ℝ) : HasDerivAt gauss (-(gauss x)*x) x := by
  have hd := (((hasDerivAt_id' x).fun_pow 2).const_mul (-(1/2):ℝ)).exp
  convert hd using 1
  unfold gauss
  norm_num
  ring

lemma weight_deriv (k : ℕ) : deriv (weight k) =
    (fun x => (k:ℝ)*weight (k-1) x) - weight (k+1) := by
  funext x
  have hd := (((hasDerivAt_id' x).fun_pow k).mul (gauss_deriv x)).deriv
  unfold weight
  apply hd.trans
  rw [Pi.sub_apply,pow_succ]
  ring

private lemma weight_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, |weight k x| ≤ C * Real.exp (-(1/4)*x^2) := by
  let A : ℝ := 4^k * (k.factorial:ℝ)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨1+A,by positivity,?_⟩
  intro x
  have hz := Real.pow_div_factorial_le_exp (x^2/4) (by positivity) k
  have hf : 0 < (k.factorial:ℝ) := by positivity
  rw [div_le_iff₀ hf, div_pow, div_le_iff₀ (by positivity : 0 < (4:ℝ)^k)] at hz
  have hs : (|x|^k)^2 ≤ A * Real.exp (x^2/4) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, sq_abs]
    unfold A
    exact hz.trans_eq (by ring)
  have ht : |x|^k ≤ (1+A)*Real.exp (x^2/4) := by
    have ho : 1 ≤ Real.exp (x^2/4) := Real.one_le_exp_iff.mpr (by positivity)
    nlinarith [sq_nonneg (|x|^k - 1/2)]
  rw [weight, abs_mul, abs_pow, gauss, abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans_eq
  rw [mul_assoc, ← Real.exp_add, show x^2/4+ -(1/2)*x^2 = -(1/4)*x^2 by ring]

private lemma weight_single (n k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, |iteratedDeriv n (weight k) x| ≤ C * Real.exp (-(1/4)*x^2) := by
  induction n generalizing k with
  | zero => simpa only [iteratedDeriv_zero] using weight_bound k
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih (k-1)
    obtain ⟨B,hB,hb⟩ := ih (k+1)
    refine ⟨k*A+B,by positivity,?_⟩
    intro x
    have hc := (weight_smooth (k-1)).of_le (cd_inf n)
    have hd := (weight_smooth (k+1)).of_le (cd_inf n)
    rw [iteratedDeriv_succ', weight_deriv,
      iteratedDeriv_sub (contDiffAt_const.mul hc.contDiffAt) hd.contDiffAt,
      iteratedDeriv_const_mul_field]
    apply (abs_sub _ _).trans
    rw [abs_mul, Nat.abs_cast, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha x) (by positivity)) (hb x)

lemma weight_uniform (N k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n ≤ N, ∀ x : ℝ,
    |iteratedDeriv n (weight k) x| ≤ C * Real.exp (-(1/4)*x^2) := by
  induction N with
  | zero =>
    obtain ⟨A,hA,h⟩ := weight_single 0 k
    exact ⟨A,hA,fun n hn => by rw [show n = 0 by omega]; exact h⟩
  | succ N ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,hB,h'⟩ := weight_single (N+1) k
    refine ⟨A+B,by positivity,fun n hn x => ?_⟩
    rcases hn.eq_or_lt with rfl | hlt
    · exact (h' x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le)
        (Real.exp_pos _).le)
    · exact (h n (by omega) x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le)
        (Real.exp_pos _).le)

lemma terms_eq (k : ℕ) (f : ℝ → ℝ) : terms k f = f * weight k := by
  funext x
  rw [terms,Pi.mul_apply,weight,mul_comm]

lemma terms_uniform (N k : ℕ) : ∃ A : ℝ, 0 < A ∧
    ∀ C f, Regular N C f → ∀ n ≤ N, ∀ x : ℝ,
      |iteratedDeriv n (terms k f) x| ≤ C*A * Real.exp (-(1/4)*x^2) := by
  obtain ⟨L,hL,hb⟩ := weight_uniform N k
  refine ⟨2^N*L,by positivity,?_⟩
  intro C f hf n hn x
  rw [terms_eq]
  have hc := hf.pos
  refine (product_bound (hf.smooth.contDiffAt.of_le (cd_le hn))
    ((weight_smooth k).contDiffAt.of_le (cd_inf n)) hc.le
    (fun i hi => hf.bound i (hi.trans hn) x)
    (fun i hi => hb i (hi.trans hn) x)).trans ?_
  simp only [mul_assoc]
  gcongr
  norm_num


lemma terms_controlled (N k : ℕ) : ∃ A : ℝ, 0 < A ∧
    ∀ C f, Regular N C f → Controlled N (C*A) (terms k f) := by
  obtain ⟨A,hA,h⟩ := terms_uniform N k
  refine ⟨A,hA,?_⟩
  intro C f hf
  have hc := hf.pos
  refine ⟨by positivity,?_,?_⟩
  · rw [terms_eq]
    exact hf.smooth.mul ((weight_smooth _).of_le (cd_inf _))
  · intro n hn x
    refine (h C f hf n hn x).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x]))
      (mul_pos hc hA).le

def cutoffError (T : ℝ) := terms 0 (stretch cutoff (width T) - fun _ => 1)

lemma cutoffError_eq (T x : ℝ) :
    terms 0 (stretch cutoff (width T)) x = gauss x + cutoffError T x := by
  simp only [cutoffError,terms,Pi.sub_apply]
  ring

private lemma cutoffError_near {T x : ℝ} (ht : 0 < T) (hx : x^2 < T) :
    cutoffError T =ᶠ[𝓝 x] (fun _ => 0) := by
  have hn : ∀ᶠ y : ℝ in 𝓝 x, y^2 < T :=
    ((continuous_id.pow 2).tendsto x).eventually (gt_mem_nhds hx)
  filter_upwards [hn] with y hy
  have he : (y/width T)^2 ≤ 1/2 := by
    rw [div_pow,width_sq ht,div_le_iff₀ (by positivity)]
    linarith
  simp only [cutoffError, terms, Pi.sub_apply, stretch, cutoff_one he, sub_self, mul_zero]

/-- The removed part of the Gaussian costs exp(-T/8) in every prescribed
derivative norm. -/
theorem cutoffError_controlled (N : ℕ) : ∃ A : ℝ, 0 < A ∧
    ∀ T : ℝ, 2 ≤ T → Controlled N (Real.exp (-T/8)*A) (cutoffError T) := by
  obtain ⟨C,hC,hc⟩ := cutoff_uniform N
  obtain ⟨B,hB,hb⟩ := terms_uniform N 0
  refine ⟨(C+1)*B,by positivity,?_⟩
  intro T hT
  have ht : 0 < T := by linarith
  have hw : 1 ≤ width T := by
    nlinarith [width_pos ht,width_sq ht]
  have hf := (hc (width T) hw).toRegular.diff_one
  refine ⟨by positivity,?_,?_⟩
  · rw [cutoffError,terms_eq]
    exact hf.smooth.mul ((weight_smooth _).of_le (cd_inf _))
  · intro n hn x
    rcases lt_or_ge (x^2) T with hx | hx
    · rw [(cutoffError_near ht hx).iteratedDeriv_eq n,iteratedDeriv_const,ite_self,abs_zero]
      unfold envelope
      positivity
    · refine (hb _ _ hf n hn x).trans ?_
      rw [mul_comm (Real.exp _), mul_assoc ((C+1)*B), envelope, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private lemma terms_jet (hf : ContDiff ℝ N f) {n k : ℕ} (hn : n ≤ N) (hk : n ≤ k) :
    iteratedDeriv n (terms k f) 0 = (k.descFactorial n:ℝ) * (0:ℝ)^(k-n) * f 0 := by
  have he : terms k f = (fun x => x^k) * (gauss*f) := by
    funext x
    simp only [terms,Pi.mul_apply,mul_assoc]
  have hp : ContDiffAt ℝ n (fun x : ℝ => x^k) 0 := by fun_prop
  have hg : ContDiff ℝ n (gauss*f) := (gauss_smooth.of_le (cd_inf n)).mul (hf.of_le (cd_le hn))
  rw [he,iteratedDeriv_mul hp hg.contDiffAt,
    Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
  · simp [iteratedDeriv_pow,gauss]
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    rw [iteratedDeriv_pow,zero_pow (by omega : k-i ≠ 0)]
    ring

lemma terms_vanish (hf : ContDiff ℝ N f) {n k : ℕ} (hn : n ≤ N) (hk : n < k) :
    iteratedDeriv n (terms k f) 0 = 0 := by
  rw [terms_jet hf hn hk.le,zero_pow (by omega : k-n ≠ 0)]
  ring

/-- The first surviving right derivative of x^k exp(-x²/2) f(x) equals k!
f(0). -/
lemma terms_boundary (hf : ContDiff ℝ N f) (hk : k ≤ N) :
    iteratedDeriv k (terms k f) 0 = (k.factorial:ℝ) * f 0 := by
  rw [terms_jet hf hk le_rfl,Nat.descFactorial_self, Nat.sub_self,pow_zero,mul_one]

end AbsoluteMoment.Atomic.Central

