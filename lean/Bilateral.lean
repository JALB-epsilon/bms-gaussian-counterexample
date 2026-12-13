import Mathlib.Analysis.Fourier.ZMod

/-!
# The signed grids of Section 8

The calculations are exact for any grid size and either phase. The displacement
is a real Fourier polynomial times the inverse phase. After the forward grid
average, its linear contribution is the prescribed symbol times the input
coordinate on the whole central range, including the zeroth harmonic.
-/

noncomputable section
namespace SignedGrid
open Finset ZMod AddChar Complex
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

def mode (k : ℤ) (r : ZMod n) : ℂ := stdAddChar ((k : ZMod n) * r)

lemma mode_formula (k : ℤ) (r : ZMod n) :
    mode k r = Complex.exp (2 * Real.pi * I * (k : ℂ) * (r.val : ℂ) / n) := by
  have h := stdAddChar_coe (N := n) (k * (r.val : ℤ))
  rw [Int.cast_mul, Int.cast_natCast, natCast_zmod_val] at h
  simpa only [mode, Int.cast_mul, Int.cast_natCast, mul_assoc] using h

lemma mode_neg (k : ℤ) (r : ZMod n) :
    mode (-k) r = conj (mode k r) := by
  simp only [mode, Int.cast_neg, neg_mul, map_neg_eq_conj]

lemma mode_mul (k j : ℤ) (r : ZMod n) :
    mode k r * mode (-j) r = mode (k - j) r := by
  rw [mode, mode, mode, ← map_add_eq_mul, Int.cast_neg, Int.cast_sub, sub_eq_add_neg, add_mul]

lemma mean_mode (n : ℕ) [NeZero n] (k : ℤ) :
    (∑ r : ZMod n, mode k r) = if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
  simp only [← intCast_zmod_eq_zero_iff_dvd]
  unfold mode
  split_ifs with h
  · simp only [h, zero_mul, map_zero_eq_one, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n h)

omit [NeZero n] in
lemma no_alias {j k : ℤ} (hk : 4 * k.natAbs < 3 * n)
    (hj : 32 * j.natAbs ≤ n) :
    (n : ℤ) ∣ k - j ↔ j = k := by
  constructor
  · intro h
    have hm : (k-j).natAbs < (n : ℤ).natAbs := by
      have := Int.natAbs_sub_le k j
      omega
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hm)).symm
  · rintro rfl
    simp

def synth (s : Finset ℤ) (c : ℤ → ℂ) (r : ZMod n) : ℂ :=
  ∑ j ∈ s, c j * mode (-j) r

lemma real_synth (s : Finset ℤ) (c : ℤ → ℂ)
    (hs : ∀ j, j ∈ s ↔ -j ∈ s) (hc : ∀ j, c (-j) = conj (c j))
    (r : ZMod n) : conj (synth s c r) = synth s c r := by
  unfold synth
  rw [map_sum]
  refine sum_bijective (fun j : ℤ => -j) (Equiv.neg ℤ).bijective hs ?_
  intro j _
  rw [map_mul, hc, neg_neg, mode_neg, starRingEnd_self_apply]

lemma extract (s : Finset ℤ) (c : ℤ → ℂ)
    (hsize : ∀ j ∈ s, 32 * j.natAbs ≤ n) (k : ℤ) (hk : 4 * k.natAbs < 3 * n) :
    (∑ r : ZMod n, mode k r * synth s c r) =
      if k ∈ s then (n : ℂ) * c k else 0 := by
  unfold synth
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (j : ℤ) (hjs : j ∈ s) :
      (∑ r : ZMod n, mode k r * (c j * mode (-j) r)) =
          if j = k then (n : ℂ) * c j else 0 := by
    simp only [mul_left_comm (mode k _) (c j), mode_mul, ← Finset.mul_sum,
      mean_mode, no_alias hk (hsize j hjs)]
    split_ifs <;> ring
  rw [sum_congr rfl h, sum_ite_eq']

def rate (a : ℝ) (k : ℤ) : ℂ := -(a : ℂ) + 2 * Real.pi * I * k

lemma rate_conj (a : ℝ) (k : ℤ) :
    rate a (-k) = conj (rate a k) := by
  simp only [rate, Int.cast_neg, map_add, map_neg, map_mul, map_ofNat,
    Complex.conj_ofReal, map_intCast, Complex.conj_I]
  ring

lemma rate_ne_zero {a : ℝ} (ha : 0 < a) (k : ℤ) : rate a k ≠ 0 := by
  have h : (rate a k).re = -a := by simp [rate]
  intro hz
  rw [hz, Complex.zero_re] at h
  linarith

def phase (v : ℝ) := Complex.exp ((v : ℂ) * I)

lemma phase_conj (v : ℝ) : phase (-v) = conj (phase v) := by
  simp only [phase, Complex.ofReal_neg, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, mul_neg, neg_mul]

lemma phase_mul (v : ℝ) : phase v * phase (-v) = 1 := by
  simp only [phase, Complex.ofReal_neg, neg_mul, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero]

def delta (a v : ℝ) (s : Finset ℤ) (θ : ℤ → ℝ) (u : ℤ → ℂ)
    (r : ZMod n) : ℂ :=
  phase (-v) * synth s (fun k => θ k * u k / rate a k) r

theorem delta_conj (a v : ℝ) (s : Finset ℤ) (θ : ℤ → ℝ) (u : ℤ → ℂ)
    (hs : ∀ j, j ∈ s ↔ -j ∈ s) (hθ : ∀ j, θ (-j) = θ j)
    (hu : ∀ j, u (-j) = conj (u j)) (r : ZMod n) :
    delta a (-v) s θ u r = conj (delta a v s θ u r) := by
  unfold delta
  rw [map_mul, ← phase_conj, real_synth _ _ hs]
  intro j
  rw [hθ, hu, rate_conj, map_div₀, map_mul, Complex.conj_ofReal]

/-- Exact constant and first variation from one site level with either sign.
The parameter v absorbs the signed phase τ a vₗ. -/
theorem linear_grid {a : ℝ} (ha : 0 < a) (v : ℝ) (s : Finset ℤ)
    (θ : ℤ → ℝ) (u : ℤ → ℂ) (P : ℂ)
    (hsize : ∀ j ∈ s, 32 * j.natAbs ≤ n) (hsupp : ∀ j ∉ s, θ j = 0)
    (k : ℤ) (hk : 4 * k.natAbs < 3 * n) :
    phase v * P / n * (∑ r : ZMod n, mode k r *
      (1 + rate a k * delta a v s θ u r)) =
    (if k = 0 then phase v * P else 0) + P * θ k * u k := by
  let c : ℤ → ℂ := fun j => θ j * u j / rate a j
  have h (r : ZMod n) : mode k r * (1 + rate a k * delta a v s θ u r) =
      mode k r + rate a k * phase (-v) * (mode k r * synth s c r) := by
    unfold delta c
    ring
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hr := rate_ne_zero ha k
  have hm : (n : ℤ) ∣ k ↔ k = 0 := by
    simpa using (no_alias (n := n) (j := 0) hk (by simp)).trans eq_comm
  rw [sum_congr rfl (fun i _ => h i), sum_add_distrib, ← Finset.mul_sum,
    mean_mode, extract s c hsize k hk]
  have hs : (if k ∈ s then (n : ℂ) * c k else 0) = (n : ℂ) * c k := by
    split_ifs with hk'
    · rfl
    · simp [c, hsupp k hk']
  rw [hs, mul_add]
  congr 1
  · simp only [hm]
    split_ifs <;> field_simp
    ring
  · calc
      _ = phase v * phase (-v) * (P * θ k * u k) := by
        dsimp [c]
        field_simp
      _ = _ := by rw [phase_mul, one_mul]

/-- The two signs share the same input, including in the zeroth mode. -/
theorem reflected_grid {a : ℝ} (ha : 0 < a) (v : ℝ) (s : Finset ℤ)
    (θ : ℤ → ℝ) (u : ℤ → ℂ) (P : ℂ)
    (hs : ∀ j, j ∈ s ↔ -j ∈ s) (hθ : ∀ j, θ (-j) = θ j)
    (hu : ∀ j, u (-j) = conj (u j))
    (hsize : ∀ j ∈ s, 32 * j.natAbs ≤ n) (hsupp : ∀ j ∉ s, θ j = 0)
    (k : ℤ) (hk : 4 * k.natAbs < 3 * n) :
    phase (-v) * P / n * (∑ r : ZMod n, mode k r *
        (1 + rate a k * conj (delta a v s θ u r))) =
    (if k = 0 then phase (-v) * P else 0) + P * θ k * u k := by
  simp only [← delta_conj a v s θ u hs hθ hu]
  exact linear_grid ha (-v) s θ u P hsize hsupp k hk

end SignedGrid

#print axioms SignedGrid.mode_formula
#print axioms SignedGrid.delta_conj
#print axioms SignedGrid.linear_grid
#print axioms SignedGrid.reflected_grid
