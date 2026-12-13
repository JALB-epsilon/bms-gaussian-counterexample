import CircleGrid
/-!
# Multiplication on integer bands

Recover each input band by exact quadrature on a grid finer than
both frequency ranges. The bound for grid averages then applies to
the product of the recovered coefficient and the smooth multiplier.
Only five neighboring bands can meet the output band.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IntegerBands
open SectionNine SignedGrid Set Filter
open scoped Topology

variable {ψ : Family} {C M R : ℝ} {k j n : ℕ} {f : Profile} {u : Seq}

lemma index_bound {i : ℤ} (hi : i ∈ index k) : i.natAbs ≤ 2 * 2^k := by
  have hh := Finset.mem_Icc.mp hi
  have hl : -(((2*2^k:ℕ):ℤ)) ≤ i := by exact_mod_cast hh.1
  have hr : i ≤ ((2*2^k:ℕ):ℤ) := by exact_mod_cast hh.2
  omega

lemma test_synth [NeZero n] (ψ : Family) (k : ℕ) (u : Seq) (r : ZMod n) :
    test ψ k u (-(r.val / (n:ℝ))) = synth (index k) (piece ψ k u) r := by
  unfold test poly synth
  apply Finset.sum_congr rfl
  intro i _
  rw [mode_formula,wave]
  push_cast
  congr 2
  ring

lemma sample_recovery [NeZero n] (hp : Bands ψ C)
    (h1 : 64*2^j ≤ n) (h2 : 64*2^k < n)
    (f : Profile) (u : Seq) (i : ℤ) (hi : i ∈ index k) :
    gridMean (fun r : ZMod n => samples (fun x =>
      test ψ j u (-(r.val / (n:ℝ))) * f x)) i = samples f i * piece ψ j u i := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hs : ∀ l ∈ index j, 32*l.natAbs ≤ n := by
    intro l hl
    have := index_bound hl
    omega
  have ht : 4*i.natAbs < 3*n := by
    have := index_bound hi
    omega
  simp only [gridMean, samples, test_synth, ← mul_assoc, ← Finset.sum_mul]
  rw [extract (index j) (piece ψ j u) hs i ht]
  by_cases h : i ∈ index j
  · rw [if_pos h,inv_mul_cancel_left₀ hn,mul_comm]
  · have hz : cutoff ψ j i = 0 := by
      by_contra hc
      exact h (mem_index_of_ne hp hc)
    simp [h,piece,hz]

lemma product_piece (hp : Bands ψ C) (hf : Symbol k M f)
    (hR : 0 ≤ R) (hu : BandBound ψ R u) (j : ℕ) (y : ℝ) :
    ‖test ψ k (samples f * piece ψ j u) y‖ ≤ 4096*C*M*R := by
  let n := 64 * 2^j + 64 * 2^k + 1
  have hn : 0 < n := by unfold n; omega
  letI : NeZero n := ⟨hn.ne'⟩
  let g : ZMod n → Profile :=
    fun r x => test ψ j u (-(r.val / (n:ℝ))) * f x
  have hM := hf.nonneg
  have hC := hp.nonneg
  have hg (r : ZMod n) : Symbol k (R*M) (g r) :=
    (hf.const_mul _).mono (mul_le_mul_of_nonneg_right (hu j _) hM)
  have he : test ψ k (samples f * piece ψ j u) y =
      test ψ k (gridMean (fun r => samples (g r))) y := by
    unfold test poly
    apply Finset.sum_congr rfl
    intro i hi
    have e := sample_recovery (j:=j) (n:=n) hp (by unfold n;omega) (by unfold n;omega) f u i hi
    change gridMean (fun r => samples (g r)) i = _ at e
    simp only [piece,Pi.mul_apply] at e ⊢
    rw [e]
  have hkn : dyad k ≤ (n:ℝ) := by
    unfold dyad
    exact_mod_cast (show 2^k ≤ n by unfold n; omega)
  rw [he]
  apply (grid_symbol hp (mul_nonneg hR hM) hg y).trans
  have hd : dyad k / n ≤ 1 := (div_le_one (by positivity)).mpr hkn
  have ha : 0 ≤ 2048*C*(R*M) := by positivity
  exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hd) ha).trans (le_of_eq (by ring))

def circleConstant (C : ℝ) := 5 * 4096 * C

theorem multiply_band (hp : Bands ψ C) (hf : Symbol k M f)
    (hR : 0 ≤ R) (hu : BandBound ψ R u) (y : ℝ) :
    ‖test ψ k (samples f * u) y‖ ≤ circleConstant C * M * R := by
  have hC := hp.nonneg
  have hM := hf.nonneg
  have hh (i : ℤ) (hi : (i:ℝ) ∈ Window k) :
      (samples f * u) i = (∑ j ∈ neighbors k, samples f * piece ψ j u) i := by
    have h := hp.finite_partition (x:=(i:ℝ)) (S:=neighbors k) (fun j hj => by
      have h1 := Window.close hi hj
      have h2 := Window.close hj hi
      exact Finset.mem_Icc.mpr ⟨by omega,h2⟩)
    simp only [Finset.sum_apply,Pi.mul_apply,piece]
    rw [← Finset.mul_sum, ← Finset.sum_mul, h, one_mul]
  rw [test_congr hp hh, test_sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => product_piece hp hf hR hu j y)).trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right
    (show ((neighbors k).card:ℝ) ≤ 5 by exact_mod_cast neighbors_card k)
    (by positivity)).trans (le_of_eq (by unfold circleConstant;ring))

end IntegerBands
