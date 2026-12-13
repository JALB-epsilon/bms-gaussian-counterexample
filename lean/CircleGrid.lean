import CircleKernels
import SevenCost

/-!
# Integer grid bound in Section 7

Translation of a trigonometric polynomial turns multiplication by the
grid character into a shift by r/n. The sum of the periodized majorants
over the grid controls a whole level, including its normalization by n.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IntegerBands

open SectionNine Set Filter SignedGrid
open SectionSeven (Cost)
open scoped Topology

variable {ψ : Family} {C M : ℝ} {k n : ℕ} [NeZero n]

def gridMean (u : ZMod n → Seq) (i : ℤ) : ℂ :=
  (n:ℂ)⁻¹ * ∑ r : ZMod n, mode i r * u r i

lemma test_gridMean (ψ : Family) (k : ℕ) (u : ZMod n → Seq) (y : ℝ) :
    test ψ k (gridMean u) y =
    (n:ℂ)⁻¹ * ∑ r : ZMod n, test ψ k (u r) (y + r.val / (n:ℝ)) := by
  simp only [test, poly, piece, gridMean, Finset.mul_sum, Finset.sum_mul, wave_shift]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem grid_estimate (hp : Bands ψ C) (hM : 0 ≤ M) {u : ZMod n → Seq}
    (hu : ∀ r y, ‖test ψ k (u r) y‖ ≤ 1024*C*M * period (dyad k) y) (y : ℝ) :
    ‖test ψ k (gridMean u) y‖ ≤ 2048*C*M*(1+dyad k/n) := by
  rw [test_gridMean,norm_mul,norm_inv,Complex.norm_natCast]
  have hC := hp.nonneg
  calc
    _ ≤ (n:ℝ)⁻¹ * ∑ r : ZMod n, 1024*C*M*period (dyad k) (y + r.val / (n:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => hu r _))
    _ = 1024*C*M*((∑ r : ZMod n, period (dyad k) (y+r.val/(n:ℝ)))/n) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ 1024*C*M*(2 * (1+dyad k/n)) :=
      mul_le_mul_of_nonneg_left (period_grid _ (dyad_pos k) y) (by positivity)
    _ = _ := by ring

theorem grid_symbol (hp : Bands ψ C) (hM : 0 ≤ M) {f : ZMod n → Profile}
    (hf : ∀ r, Symbol k M (f r)) (y : ℝ) :
    ‖test ψ k (gridMean (fun r => samples (f r))) y‖ ≤ 2048*C*M*(1+dyad k/n) :=
  grid_estimate hp hM (fun r => period_bound hp hM (hf r)) y

lemma test_sum {ι : Type*} (ψ : Family) (k : ℕ) (u : ι → Seq) (s : Finset ι) (y : ℝ) :
    test ψ k (∑ a ∈ s, u a) y = ∑ a ∈ s, test ψ k (u a) y := by
  simp only [test, poly, piece, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

lemma hasSum_test {ι : Type*} {u : ι → Seq} {v : Seq} (h : ∀ i, HasSum (fun a => u a i) (v i))
    (ψ : Family) (k : ℕ) (y : ℝ) :
    HasSum (fun a => test ψ k (u a) y) (test ψ k v y) := by
  have hv : Tendsto (fun s : Finset ι => ∑ i ∈ s, u i) atTop (𝓝 v) := by
    rw [tendsto_pi_nhds]
    intro i
    simp only [Finset.sum_apply]
    exact h i
  have hh := (test_continuous ψ k y).continuousAt.tendsto.comp hv
  simpa only [Function.comp_def, test_sum] using hh

lemma test_congr (hp : Bands ψ C) {u v : Seq}
    (he : ∀ i : ℤ, (i:ℝ) ∈ Window k → u i = v i) (y : ℝ) :
    test ψ k u y = test ψ k v y := by
  unfold test poly
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : cutoff ψ k i = 0
  · simp [piece,hz]
  · simp [piece,he i (hp.in_window hz)]

lemma test_tsum_window {ι : Type*} {u : ι → Seq} (hp : Bands ψ C)
    (hu : ∀ i : ℤ, (i:ℝ) ∈ Window k → Summable (fun a => u a i)) (y : ℝ) :
    HasSum (fun a => test ψ k (u a) y) (test ψ k (fun i => ∑' a, u a i) y) := by
  classical
  let w : ι → Seq := fun a i => if (i:ℝ) ∈ Window k then u a i else 0
  have hw (i : ℤ) : Summable (fun a => w a i) := by
    by_cases hi : (i:ℝ) ∈ Window k
    · simpa [w,hi] using hu i hi
    · simp [w,hi]
  have he (a : ι) : test ψ k (u a) y = test ψ k (w a) y :=
    test_congr hp (fun i hi => by simp [w,hi]) y
  simp_rw [he]
  rw [test_congr (v := fun i => ∑' a, w a i) hp (fun i hi => by simp [w,hi]) y]
  exact hasSum_test (u:=w) (fun i => (hw i).hasSum) ψ k y

def sumWithin {ι : Type*} (p : ι → Prop) (f : ι → Profile) (i : ℤ) : ℂ :=
  ∑' a, {j | p j}.indicator (fun j => f j i) a

theorem cost_period {ι : Type*} {p : ι → Prop} {f : ι → Profile}
    (hp : Bands ψ C) (hf : Cost k M p f) (y : ℝ) :
    ‖test ψ k (sumWithin p f) y‖ ≤ 1024*C*M * period (dyad k) y := by
  classical
  obtain ⟨d,hd,hs,hh,hb⟩ := hf
  let u : ι → Seq := fun a i => {j | p j}.indicator (fun j => f j i) a
  have hu (i : ℤ) (hi : (i:ℝ) ∈ Window k) : Summable (fun a => u a i) := by
    apply Summable.of_norm_bounded hs
    intro a
    by_cases ha : p a
    · simpa [u,ha] using (hb a ha).value hi
    · simpa [u,ha] using hd a
  change ‖test ψ k (fun i => ∑' a, u a i) y‖ ≤ _
  rw [←(test_tsum_window (u:=u) hp hu y).tsum_eq]
  have hC := hp.nonneg
  have hP := period_nonneg (dyad_pos k).le y
  apply (tsum_of_norm_bounded (hs.hasSum.mul_left (1024*C) |>.mul_right (period (dyad k) y)) _).trans
  · gcongr
  · intro a
    by_cases ha : p a
    · have he : u a = samples (f a) := by funext i; simp [u,samples,ha]
      rw [he]
      exact period_bound hp (hd a) (hb a ha) y
    · have hz : u a = 0 := by funext i; simp [u,ha]
      rw [hz]
      simp only [test,poly,piece,Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,norm_zero]
      have := hd a
      positivity

end IntegerBands
