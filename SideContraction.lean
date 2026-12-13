import SideTransport
import SideWeights

/-!
# The coefficient map for the side profile

The main term is diagonal with a positive lower bound. The remaining
operator is estimated after summation in the absolute weights of the
period cells.
-/

namespace AbsoluteMoment.Atomic.Side

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section

def raw (K : ℕ) (σ : ℝ) (z : ℤ → ℂ) (a : Seq) (n : ℕ) :=
  ∑' q, ((wtQ q:ℂ)*z q^n) * localMoment (profile (rate K) a) (argQ σ q) n

def offDiagonal (K : ℕ) (σ : ℝ) (z : ℤ → ℂ) (a b : Seq) (n : ℕ) :=
  ∑' q, ((wtQ q:ℂ)*z q^n) * ((rate K:ℂ)*Complex.I * defect K a b (argQ σ q) n)

def update (K : ℕ) (σ : ℝ) (z : ℤ → ℂ) (r a : Seq) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    a n + 4 / diagQ z n * ((r n / (1/σ^4)^n - (raw K σ z a n).re) / n)

variable {s K n : ℕ} {σ R D c H T : ℝ} {a b : Seq} {z : ℤ → ℂ}

theorem arg_le (hσ : 4 ≤ σ) (q : ℤ) : |argQ σ q| ≤ 1/4 :=
  (abs_argQ_le hσ q).trans (one_div_le_one_div_of_le (by norm_num) hσ)

theorem raw_sum (hσ : 4 ≤ σ) (hz : ∀ q, ‖z q‖ ≤ 1)
    (ha : Ready (rate K) a) (n : ℕ) :
    HasSum (fun q => ((wtQ q:ℂ)*z q^n) *
      localMoment (profile (rate K) a) (argQ σ q) n) (raw K σ z a n) :=
  (sideQ_series hσ 1 ha.prof_cont (profile_le _ _) hz n).1.hasSum

theorem offDiagonal_eq (hσ : 4 ≤ σ) (hK : 0 < K) (hz : ∀ q, ‖z q‖ ≤ 1)
    (ha : Ready (rate K) a) (hb : Ready (rate K) b)
    (sa : Size s a R) (sb : Size s b R) (hn : 0 < n) :
    offDiagonal K σ z a b n =
      (∑' q, (wtQ q:ℂ)*z q^n) * (((a n-b n:ℝ):ℂ)/4) -
        (raw K σ z a n - raw K σ z b n) / (n:ℂ) := by
  have he := ((summable_weighted hz n).hasSum.mul_right (((a n-b n:ℝ):ℂ)/4)).sub
    (((raw_sum hσ hz ha n).sub (raw_sum hσ hz hb n)).div_const (n:ℂ))
  apply HasSum.tsum_eq
  apply he.congr_fun
  intro q
  symm
  change ((wtQ q:ℂ)*z q^n) * (((a n-b n:ℝ):ℂ)/4) -
    (((wtQ q:ℂ)*z q^n) * localMoment (profile (rate K) a) (argQ σ q) n -
    ((wtQ q:ℂ)*z q^n) * localMoment (profile (rate K) b) (argQ σ q) n) / n = _
  rw [←mul_sub,local_difference hK ha hb sa sb (arg_le hσ q) hn]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem update_diff (hσ : 4 ≤ σ) (hK : 0 < K) (hz : ∀ q, ‖z q‖ ≤ 1)
    (ha : Ready (rate K) a) (hb : Ready (rate K) b)
    (sa : Size s a R) (sb : Size s b R) (hn : 0 < n)
    (hc : 0 < diagQ z n) (r : Seq) :
    update K σ z r a n - update K σ z r b n =
      4 / diagQ z n * (offDiagonal K σ z a b n).re := by
  rw [update,update,if_neg hn.ne',if_neg hn.ne',
    offDiagonal_eq hσ hK hz ha hb sa sb hn]
  rw [show ((((a n-b n:ℝ):ℂ)/4)) = (((a n-b n)/4:ℝ):ℂ) by push_cast;rfl,
    show (n:ℂ) = ((n:ℝ):ℂ) by simp,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im, mul_zero,sub_zero,
    Complex.div_ofReal_re,Complex.sub_re]
  unfold diagQ at *
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring


def weightSum := ∑' q, wtQ q

theorem weightSum_pos : 0 < weightSum :=
  (wtQ_pos 0).trans_le (summable_wtQ.le_tsum _ (fun q _ => (wtQ_pos q).le))

theorem offDiagonal_size (hσ : 4 ≤ σ) (hK : 0 < K) (hz : ∀ q, ‖z q‖ ≤ 1)
    (sa : Size s a R) (sb : Size s b R) (sd : Size s (a-b) D)
    (hh : Budget s (fun t => (inner t:ℂ)) H)
    (ht : Budget s (fun t => ((t * outer t : ℝ):ℂ)) T)
    (hs : 1/σ * (T + motionCost s K H * R) ≤ 1/2) :
    Size s (offDiagonal K σ z a b) (weightSum * rate K *
      (2 * (motionCost s K H * D * (6 * (1/σ * (T + motionCost s K H * R)))))) := by
  let L := 2 * (motionCost s K H * D * (6 * (1/σ * (T + motionCost s K H * R))))
  let f (q : ℤ) (n : ℕ) := ((wtQ q:ℂ)*z q^n) *
    ((rate K:ℂ)*Complex.I * defect K a b (argQ σ q) n)
  have hA := rate_pos hK
  have hf (q : ℤ) : Size s (f q) (wtQ q * rate K * L) := by
    apply (defect_size sa sb sd hK hh ht (abs_argQ_le hσ q) hs).shift
      (mul_nonneg (wtQ_pos q).le hA.le)
    intro n
    unfold f
    rw [norm_mul,norm_mul ((rate K:ℂ)*Complex.I),norm_mul (rate K:ℂ),
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,Complex.norm_I,mul_one,mul_assoc]
    exact mul_le_mul_of_nonneg_right (coeff_norm_le hz n q) (by positivity)
  apply Size.tsum hf ((summable_wtQ.mul_right _).mul_right _)
  rw [tsum_mul_right,tsum_mul_right]
  exact le_rfl

def lipCost (s K : ℕ) (c H T R : ℝ) :=
  4 / c * (weightSum * rate K * (2 * (motionCost s K H *
    (6 * (T + motionCost s K H * R)))))

theorem update_contracts (hσ : 4 ≤ σ) (hK : 0 < K) (hz : ∀ q, ‖z q‖ ≤ 1)
    (ha : Ready (rate K) a) (hb : Ready (rate K) b)
    (sa : Size s a R) (sb : Size s b R) (sd : Size s (a-b) D)
    (hh : Budget s (fun t => (inner t:ℂ)) H)
    (ht : Budget s (fun t => ((t * outer t : ℝ):ℂ)) T)
    (hs : 1/σ * (T + motionCost s K H * R) ≤ 1/2)
    (hc : 0 < c) (hl : ∀ n : ℕ, c ≤ diagQ z n)
    (hlip : lipCost s K c H T R / σ ≤ 1/2) (r : Seq) :
    Size s (update K σ z r a - update K σ z r b) (D/2) := by
  have hh' := offDiagonal_size hσ hK hz sa sb sd hh ht hs
  apply Size.mono (D := 4/c * (weightSum * rate K *
      (2 * (motionCost s K H * D * (6 * (1/σ * (T + motionCost s K H * R)))))))
  · apply hh'.shift (by positivity : (0:ℝ) ≤ 4/c)
    intro n
    rw [Pi.sub_apply]
    by_cases hn : n = 0
    · simp only [hn,update,if_true,sub_zero,norm_zero]
      positivity
    have hpos := hc.trans_le (hl n)
    rw [update_diff hσ hK hz ha hb sa sb (Nat.pos_of_ne_zero hn) hpos,
      Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 4 / diagQ z n)]
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hc (hl n))
      (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)
  · apply le_trans _ ((mul_le_mul_of_nonneg_right hlip sd.nonneg).trans
      (le_of_eq (by ring : 1/2*D = D/2)))
    unfold lipCost
    exact le_of_eq (by ring)

theorem update_solution (hσ : 4 ≤ σ) (hz : ∀ q, ‖z q‖ ≤ 1)
    (ha : Ready (rate K) a) (r : Seq) (hf : update K σ z r a = a)
    (hn : 0 < n) (hd : 0 < diagQ z n) :
    (∫ w in (-1:ℝ)..1, sideKernel σ (1/σ^4) (profile (rate K) a) z n w).re = r n := by
  have h := congrFun hf n
  rw [update,if_neg hn.ne',add_eq_left] at h
  have h0 : 0 < σ := by linarith
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := (mul_eq_zero.mp h).resolve_left
    (ne_of_gt (by positivity : 0 < 4 / diagQ z n))
  have he := sub_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hp)
  rw [(sideQ_series hσ _ ha.prof_cont (profile_le _ _) hz n).2,
    ← Complex.ofReal_pow, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero]
  change (1/σ^4)^n * (raw K σ z a n).re = r n
  rw [← he, mul_div_cancel₀ _ (by positivity)]

#print axioms update_contracts
#print axioms update_solution

end
end AbsoluteMoment.Atomic.Side

