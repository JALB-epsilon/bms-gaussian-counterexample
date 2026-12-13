import DiscreteEquation
import SevenSymbols

/-!
# Periodizing the real-frequency kernel

The integer inverse transform is a trigonometric polynomial. Apply
Poisson summation to the compactly supported frequency band after
modulation by y. The resulting translates of the real inverse transform
are absolutely summable. At the points y+r/n their sum is controlled by
the same lattice sum as in the continuous correction.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace IntegerBands
open SectionNine MeasureTheory Set Asymptotics Filter
open scoped FourierTransform Topology
open MellinSampling (inverse lattice gridKernel grid_kernel_bound grid)

variable {ψ : Family} {C M : ℝ} {k : ℕ} {f : Profile}

/-- Sample a function at all integers. -/
def samples (f : Profile) (i : ℤ) := f i

def periodTerm (K y : ℝ) (g : ℤ) := K / (1+K*|y-g|)^2

def period (K y : ℝ) := ∑' g, periodTerm K y g

lemma period_nonneg {K : ℝ} (hK : 0 ≤ K) (y : ℝ) : 0 ≤ period K y :=
  tsum_nonneg (fun g => by unfold periodTerm;positivity)

def modulate (f : Profile) (y t : ℝ) := f t * Complex.exp (↑(2*Real.pi*y*t)*Complex.I)

lemma modulate_fourier (f : Profile) (y w : ℝ) :
    𝓕 (modulate f y) w = inverse f (y-w) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, modulate, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2
  ring

lemma modulated_sample (f : Profile) (y : ℝ) (i : ℤ) :
    modulate f y i = f i * wave i y := by
  unfold modulate wave
  push_cast
  congr 2
  ring

theorem period_bound (hp : Bands ψ C) (hM : 0 ≤ M) (hf : Symbol k M f) (y : ℝ) :
    ‖test ψ k (samples f) y‖ ≤ 1024*C*M * period (dyad k) y := by
  let A := 1024*C*M
  let G := modulate (part ψ k f) y
  have hC := hp.nonneg
  have hA : 0 ≤ A := by unfold A;positivity
  have hK := dyad_pos k
  have hc : Continuous G := by
    have hd := hp.part_cont k hf.smooth.continuous
    exact hd.mul (by fun_prop)
  have hk : HasCompactSupport G := (hp.part_compact k f).mul_right
  have hO : G =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hk
    exact (isBigO_zero _ _).congr' hk.symm EventuallyEq.rfl
  have hbound (g : ℤ) : ‖𝓕 G (g:ℝ)‖ ≤ A * periodTerm (dyad k) y g := by
    rw [show G = modulate (part ψ k f) y from rfl, modulate_fourier]
    refine (hp.kernel hM hf _).trans ?_
    unfold A periodTerm
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by norm_num))
  have hsum : Summable (fun g : ℤ => A * periodTerm (dyad k) y g) :=
    (lattice hK y).1.mul_left A
  have hs : Summable (fun g : ℤ => 𝓕 G (g:ℝ)) := .of_norm_bounded hsum hbound
  have hpo := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two hO hs 0
  simp only [zero_add, fourier_coe_apply, Complex.ofReal_zero, mul_zero, zero_div,
    Complex.exp_zero, mul_one] at hpo
  have htr : test ψ k (samples f) y = ∑' i : ℤ, G i := by
    rw [tsum_eq_sum (s := index k)]
    · unfold test poly
      apply Finset.sum_congr rfl
      intro i _
      simp [G, modulated_sample, piece, part, samples]
    · intro i hi
      have hz : cutoff ψ k i = 0 := by
        by_contra hn
        exact hi (mem_index_of_ne hp hn)
      simp [G, modulated_sample, part, hz]
  rw [htr,hpo]
  exact (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum hbound hsum).trans_eq (tsum_mul_left))

lemma val_fin {n : ℕ} [NeZero n] (r : Fin n) : (ZMod.finEquiv n r).val = r.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- The sum of all periodized majorants over the grid, divided by n,
costs at most 2(1+K/n). -/
theorem period_grid (n : ℕ) [NeZero n] {K : ℝ} (hK : 0 < K) (y : ℝ) :
    (∑ r : ZMod n, period K (y + r.val / (n:ℝ))) / n ≤ 2 * (1+K/n) := by
  obtain ⟨hs,hb⟩ := grid_kernel_bound (n := n) hK y
  rw [← (ZMod.finEquiv n).toEquiv.sum_comp, Finset.sum_div]
  have he := (Equiv.prodComm (Fin n) ℤ).tsum_eq (gridKernel K y)
  change (∑' p : Fin n × ℤ, gridKernel K y p.swap) = _ at he
  rw [hs.prod_symm.tsum_prod, tsum_fintype] at he
  refine le_trans (le_of_eq ?_) hb
  rw [← he]
  apply Finset.sum_congr rfl
  intro r _
  rw [period, ← tsum_div_const]
  apply tsum_congr
  intro g
  change periodTerm K (y + (ZMod.finEquiv n r).val / (n:ℝ)) g / n =
    gridKernel K y (g,r)
  rw [val_fin, periodTerm, gridKernel, grid]
  simp only
  rw [show y + r.val / (n:ℝ) - g = y - (g - r.val/(n:ℝ)) by ring, div_right_comm]

end IntegerBands
