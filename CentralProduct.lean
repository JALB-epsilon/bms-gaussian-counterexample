import CentralSmooth
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Multipliers and products

A factor which vanishes near both ends of the window can be multiplied
by a function controlled only on that window. The product is smooth on
the whole real line, even if the multiplier has no regularity outside.
-/

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate ContDiff
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open Construction ReturnBridge


variable {C E W x : ℝ} {N n : ℕ} {f g : ℝ → ℝ}

lemma product_bound (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hC : 0 ≤ C)
    (hb : ∀ i ≤ n, |iteratedDeriv i f x| ≤ C)
    (he : ∀ i ≤ n, |iteratedDeriv i g x| ≤ E) :
    |iteratedDeriv n (f*g) x| ≤ C*(2^n * E) := by
  rw [iteratedDeriv_mul hf hg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), ((n.choose i:ℝ) * C) * E := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (hb i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (Nat.cast_nonneg _))
        (he _ (Nat.sub_le _ _)) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring

lemma Regular.mul (h : Regular N C f) (h' : Regular N E g) :
    Regular N (C*(2^N * E)) (f*g) := by
  have hC := h.pos
  have hE := h'.pos
  refine ⟨by positivity,h.smooth.mul h'.smooth,?_⟩
  intro i hi x
  exact (product_bound (h.smooth.contDiffAt.of_le (cd_le hi))
    (h'.smooth.contDiffAt.of_le (cd_le hi)) hC.le
    (fun k hk => h.bound k (hk.trans hi) x)
    (fun k hk => h'.bound k (hk.trans hi) x)).trans (by gcongr; norm_num)

lemma Regular.diff_one (h : Regular N C f) :
    Regular N (C+1) (f - fun _ => 1) := by
  have hC := h.pos
  refine ⟨by positivity,h.smooth.sub contDiff_const,?_⟩
  intro i hi x
  rw [iteratedDeriv_sub (h.smooth.contDiffAt.of_le (cd_le hi)) contDiffAt_const,
    iteratedDeriv_const]
  exact (abs_sub _ _).trans (add_le_add (h.bound i hi x) (by split_ifs <;> norm_num))

/-- A multiplier on the closed window gives a globally smooth product, with
explicit dependence on its derivative bound. -/
lemma Localized.multiply (h : Localized N W E g) (hC : 0 < C)
    (hf : Multiplier N W C f) : Regular N (C*(2^N*E)) (f*g) := by
  have hE := h.pos
  have ho : ∀ y, W ≤ |y| → (f*g) =ᶠ[𝓝 y] (fun _ => 0) := by
    intro y hy
    filter_upwards [h.outside y hy] with z hz
    simp only [Pi.mul_apply,hz,mul_zero]
  have hi (y : ℝ) (hy : |y| < W) : ContDiffAt ℝ N f y :=
    hf.1.contDiffAt (Icc_mem_nhds (abs_lt.mp hy).1 (abs_lt.mp hy).2)
  refine ⟨by positivity,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    rcases lt_or_ge |y| W with hy | hy
    · exact (hi y hy).mul h.smooth.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (ho y hy)
  · intro i hin y
    rcases lt_or_ge |y| W with hy | hy
    · have hW : -W < W := (abs_lt.mp hy).1.trans (abs_lt.mp hy).2
      have he : ∀ k ≤ i, |iteratedDeriv k f y| ≤ C := by
        intro k hk
        have hs := (hi y hy).of_le (cd_le (hk.trans hin))
        have hm := abs_le.mp hy.le
        rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hW) hs hm]
        exact hf.2 k (hk.trans hin) y hm
      exact (product_bound ((hi y hy).of_le (cd_le hin))
        (h.smooth.contDiffAt.of_le (cd_le hin)) hC.le he
        (fun k hk => h.bound k (hk.trans hin) y)).trans (by gcongr; norm_num)
    · rw [(ho y hy).iteratedDeriv_eq i, iteratedDeriv_const, ite_self, abs_zero]
      positivity

lemma Localized.multiply_reflect (h : Localized N W E g) (hC : 0 < C)
    (hf : Multiplier N W C f) : Regular N (C*(2^N*E)) ((fun x => f (-x))*g) := by
  simpa only [Pi.mul_apply,neg_neg] using (h.reflect.multiply hC hf).reflect

end AbsoluteMoment.Atomic.Central

