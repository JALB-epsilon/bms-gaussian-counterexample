import SideSpectrum

/-!
# A fixed point in the weighted coefficient space

Only finite partial sums of the absolute values are needed here. Picard
iteration converges coefficientwise, and the geometric bound passes to
the limit on every finite subset.
-/

namespace AbsoluteMoment.Atomic.Side

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section

def Size {E : Type} [Norm E] (s : ℕ) (a : ℕ → E) (D : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∑ n ∈ S, weight s n * ‖a n‖ ≤ D

variable {s : ℕ} {D E R : ℝ}
section Basic

variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
  {a b : ℕ → V}

theorem Size.nonneg (ha : Size s a D) : 0 ≤ D := by
  simpa using ha ∅

theorem Size.mono (ha : Size s a D) (h : D ≤ E) : Size s a E :=
  fun S => (ha S).trans h

theorem Size.zero (s : ℕ) (h : 0 ≤ D) : Size s (0 : ℕ → V) D := by
  intro S
  simpa using h

theorem Size.summable (ha : Size s a D) :
    Summable (fun n => weight s n * ‖a n‖) :=
  summable_of_sum_le (fun n => mul_nonneg (weight_pos s n).le (norm_nonneg _)) ha

theorem Size.bound (ha : Size s a D) : (∑' n, weight s n * ‖a n‖) ≤ D :=
  ha.summable.tsum_le_of_sum_le ha

theorem Size.coord (ha : Size s a D) (n : ℕ) : ‖a n‖ ≤ D := by
  apply le_trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight s n))
  simpa using ha {n}

theorem Size.shift {f : ℕ → W} (ha : Size s a D) (hc : 0 ≤ E)
    (hf : ∀ n, ‖f n‖ ≤ E * ‖a n‖) : Size s f (E * D) := by
  intro S
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha S) hc)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [mul_left_comm E]
  exact mul_le_mul_of_nonneg_left (hf n) (weight_pos _ _).le

theorem Size.of_le {f : ℕ → W} (ha : Size s a D)
    (hf : ∀ n, ‖f n‖ ≤ ‖a n‖) : Size s f D := by
  simpa only [one_mul] using ha.shift (f := f) zero_le_one (fun n => by simpa using hf n)

theorem Size.add (ha : Size s a D) (hb : Size s b E) : Size s (a+b) (D+E) := by
  intro S
  apply le_trans _ (add_le_add (ha S) (hb S))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  rw [Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos _ _).le

theorem Size.neg (ha : Size s a D) : Size s (-a) D :=
  ha.of_le (fun n => by simp)

theorem Size.sub (ha : Size s a D) (hb : Size s b E) : Size s (a-b) (D+E) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Size.limit {f : ℕ → ℕ → V} (hf : ∀ᶠ k in atTop, Size s (f k) D)
    (ha : ∀ n, Tendsto (fun k => f k n) atTop (𝓝 (a n))) : Size s a D := by
  intro S
  have h : Tendsto (fun k => ∑ n ∈ S, weight s n * ‖f k n‖)
      atTop (𝓝 (∑ n ∈ S, weight s n * ‖a n‖)) :=
    tendsto_finset_sum S (fun n _ => tendsto_const_nhds.mul (ha n).norm)
  exact le_of_tendsto h (hf.mono (fun k hk => hk S))

theorem Size.tsum {ι : Type} {b : ι → ℝ} {f : ι → ℕ → V}
    (hf : ∀ i, Size s (f i) (b i)) (hb : Summable b) (hd : ∑' i, b i ≤ D) :
    Size s (fun n => ∑' i, f i n) D := by
  intro S
  have hsm (n : ℕ) : Summable (fun i => ‖f i n‖) :=
    hb.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => (hf i).coord n)
  have hsm' (n : ℕ) : Summable (fun i => weight s n * ‖f i n‖) := (hsm n).mul_left _
  have ht : Summable (fun i => ∑ n ∈ S, weight s n * ‖f i n‖) :=
    hb.of_nonneg_of_le
      (fun i => Finset.sum_nonneg (fun n _ => mul_nonneg (weight_pos s n).le (norm_nonneg _)))
      (fun i => hf i S)
  apply le_trans _ ((ht.tsum_le_tsum (fun i => hf i S) hb).trans hd)
  rw [Summable.tsum_finsetSum (f := fun n i => weight s n * ‖f i n‖) (fun n _ => hsm' n)]
  apply Finset.sum_le_sum
  intro n _
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsm n)) (weight_pos _ _).le

theorem Size.of_summable {b : ℕ → ℝ} (hb : Summable b) (hd : ∑' n, b n ≤ D)
    (hn : ∀ n, weight s n * ‖a n‖ ≤ b n) : Size s a D := by
  intro S
  refine (Finset.sum_le_sum (fun n _ => hn n)).trans ((hb.sum_le_tsum S ?_).trans hd)
  exact fun n _ => (mul_nonneg (weight_pos _ _).le (norm_nonneg _)).trans (hn n)

end Basic

theorem Budget.extract_size {f : ℝ → ℂ} (h : Budget s f D)
    (k : ℕ → ℤ) (hin : Function.Injective k) (hk : ∀ n, n ≤ (k n).natAbs) :
    Size s (fun n => coefficient f (k n)) (2*D) := h.select k hin hk

set_option maxHeartbeats 600000 in
/-- Contract a sequence in the same norm used for its Fourier expansion.
The proof only uses the radius and a global Lipschitz constant on the ball. -/
theorem fixed_point (F : (ℕ → ℝ) → ℕ → ℝ) (hR : 0 ≤ R)
    (h0 : Size s (F 0) (R/2))
    (hl : ∀ a b D, Size s a R → Size s b R → Size s (a-b) D →
      Size s (F a - F b) (D/2)) :
    ∃ a : ℕ → ℝ, Size s a R ∧ F a = a := by
  let f : ℕ → ℕ → ℝ := fun k => F^[k] 0
  have hs (k : ℕ) : f (k+1) = F (f k) := by
    simpa only [f] using Function.iterate_succ_apply' F k (0 : ℕ → ℝ)
  have hzero : f 0 = 0 := rfl
  have hball (k : ℕ) : Size s (f k) R := by
    induction k with
    | zero => exact Size.zero s hR
    | succ k ih =>
      rw [hs]
      have h := hl (f k) 0 R ih (Size.zero s hR) (by simpa)
      simpa only [sub_add_cancel, add_halves] using h.add h0
  have hd (k : ℕ) : Size s (f k - f (k+1)) (R*(1/2)^k) := by
    induction k with
    | zero =>
      rw [hzero, hs, hzero, zero_sub, pow_zero, mul_one]
      exact h0.neg.mono (by linarith)
    | succ k ih =>
      have h := hl (f k) (f (k+1)) _ (hball k) (hball _) ih
      rw [← hs, ← hs] at h
      apply h.mono
      rw [pow_succ]
      exact le_of_eq (by ring)
  have hc (n : ℕ) : CauchySeq (fun k => f k n) :=
    cauchySeq_of_le_geometric (1/2) R (by norm_num) (fun k => by
      simpa only [dist_eq_norm, Pi.sub_apply] using (hd k).coord n)
  choose a ha using fun n => cauchySeq_tendsto_of_complete (hc n)
  have hball' : Size s a R := Size.limit (Eventually.of_forall hball) ha
  refine ⟨a, hball', ?_⟩
  have he (k l : ℕ) : Size s (f k - f (k+l)) (2*R*(1/2)^k) := by
    induction k generalizing l with
    | zero =>
      rw [pow_zero, mul_one, two_mul]
      exact (hball _).sub (hball _)
    | succ k ih =>
      rw [Nat.succ_add, hs, hs]
      apply (hl _ _ _ (hball _) (hball _) (ih l)).mono
      exact le_of_eq (by rw [pow_succ]; ring)
  have he' (k : ℕ) : Size s (f k - a) (2*R*(1/2)^k) := by
    have hk : Tendsto (fun l : ℕ => k+l) atTop atTop := by
      simpa only [Nat.add_comm] using tendsto_add_atTop_nat k
    apply Size.limit (f := fun l => f k - f (k+l)) (Eventually.of_forall (he k))
    intro n
    exact (tendsto_const_nhds (x := f k n)).sub ((ha n).comp hk)
  have hff (k : ℕ) : Size s (f (k+1) - F a) (R*(1/2)^k) := by
    rw [hs]
    exact (hl _ _ _ (hball k) hball' (he' k)).mono (le_of_eq (by ring))
  have hdecay : Tendsto (fun k : ℕ => R*(1/2)^k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := R)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num))
  funext n
  have h := le_of_tendsto_of_tendsto' (((ha n).comp (tendsto_add_atTop_nat 1)).sub
      (tendsto_const_nhds (x := F a n))).norm hdecay (fun k => (hff k).coord n)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm

#print axioms fixed_point

end
end AbsoluteMoment.Atomic.Side
