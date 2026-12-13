import AtomicSupport
import Mathlib.Analysis.PSeries

/-!
# Positive brackets and the tail of the atomic masses

Section 2 uses a compact region and its complement. The estimates here are
uniform over all residues, including those with arbitrarily small probabilities.
The positive and negative sites on the integer coset force the next absolute
moment to diverge. All powers in this module are integer powers.
-/

noncomputable section
namespace AbsoluteMoment.Atomic

open MeasureTheory Set Filter
open scoped Real Topology

abbrev Site := FiveResidue × ℤ

def radius (σ : ℝ) (j : Site) := 1 + |loc fiveRep j| / σ

lemma radius_le {σ : ℝ} (hσ : 0 < σ) (j : Site) : 1 ≤ radius σ j :=
  le_add_of_nonneg_right (by positivity)

lemma radius_pos {σ : ℝ} (hσ : 0 < σ) (j : Site) : 0 < radius σ j :=
  lt_of_lt_of_le zero_lt_one (radius_le hσ j)

lemma loc_bound {σ : ℝ} (hσ : 1 ≤ σ) (j : Site) :
    1 + |loc fiveRep j| ≤ σ * radius σ j := by
  have h : 0 < σ := by linarith
  unfold radius
  rw [mul_add, mul_one, mul_div_cancel₀ _ h.ne']
  linarith

lemma integer_bound {σ : ℝ} (hσ : 1 ≤ σ) (j : Site) :
    1 + |(j.2 : ℝ)| ≤ 2 * σ * radius σ j := by
  have h := abs_sub (loc fiveRep j) (fiveRep j.1)
  have hloc : loc fiveRep j - fiveRep j.1 = (j.2 : ℝ) := by unfold loc; ring
  have h0 : 0 ≤ fiveRep j.1 := j.1.property.2.1
  have h1 : fiveRep j.1 < 1 := j.1.property.2.2
  rw [hloc, abs_of_nonneg h0] at h
  linarith [abs_nonneg (loc fiveRep j), loc_bound hσ j]

/-- In Section 2, take m = α+1, m+r = B, T = 1+√(log σ).
The constants c and g are lower bounds in the tail (including κ) and
on the compact region. A and D are the coefficients of the fast and
slow errors, respectively. The coefficient M bounds the central term. -/
structure Budget (m r : ℕ) where
  T : ℝ
  c : ℝ
  g : ℝ
  M : ℝ
  A : ℝ
  D : ℝ
  mlarge : 3 ≤ m
  Tlarge : 1 ≤ T
  cpos : 0 < c
  Mpos : 0 < M
  Anonneg : 0 ≤ A
  Dnonneg : 0 ≤ D
  near : 2 * (A+D) ≤ g
  fast : 4 * A ≤ c * T^r
  slow : 4 * D ≤ c

variable {m r : ℕ}

/-- The split uses only the upper estimates on the two corrections. -/
theorem Budget.half (b : Budget m r) {y u e d : ℝ} (hy : 1 ≤ y)
    (hnear : y ≤ b.T → b.g ≤ u) (htail : b.c / y^m ≤ u)
    (herror : |e| + |d| ≤ b.A / y^(m+r) + b.D / y^(m+2)) :
    |e| + |d| ≤ u / 2 := by
  have hy' : 0 < y := by linarith
  rcases le_total y b.T with h | h
  · have h₁ : b.A / y^(m+r) ≤ b.A := div_le_self b.Anonneg (one_le_pow₀ hy)
    have h₂ : b.D / y^(m+2) ≤ b.D := div_le_self b.Dnonneg (one_le_pow₀ hy)
    linarith [b.near, hnear h]
  · have hc := b.cpos
    have ht := b.Tlarge
    have h₁ : b.A / y^(m+r) ≤ b.c / y^m / 4 := by
      rw [pow_add, div_mul_eq_div_div_swap]
      have ha : b.A / y^r ≤ b.c / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have ht' : b.T^r ≤ y^r := by gcongr
        linarith [b.fast, mul_le_mul_of_nonneg_left ht' hc.le]
      rw [div_right_comm b.c]
      exact div_le_div_of_nonneg_right ha (by positivity)
    have h₂ : b.D / y^(m+2) ≤ b.c / y^m / 4 := by
      rw [pow_add, div_mul_eq_div_div_swap, div_right_comm b.c]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact le_trans (div_le_self b.Dnonneg (one_le_pow₀ hy)) (by linarith [b.slow])
    linarith

/-- Analytic inequalities at the actual atomic sampling locations. -/
structure Decay (σ : ℝ) (b : Budget m r) (B E D : Site → ℝ) : Prop where
  compact : ∀ j, radius σ j ≤ b.T → b.g ≤ B j
  tail : ∀ j, b.c / (radius σ j)^m ≤ B j
  upper : ∀ j, B j ≤ b.M / (radius σ j)^m
  error : ∀ j, |E j| + |D j| ≤
    b.A / (radius σ j)^(m+r) + b.D / (radius σ j)^(m+2)

variable {σ : ℝ} {b : Budget m r} {B E D : Site → ℝ}

theorem Decay.positive (h : Decay σ b B E D) (hσ : 0 < σ) (j : Site) : 0 < B j :=
  lt_of_lt_of_le (div_pos b.cpos (pow_pos (radius_pos hσ j) _)) (h.tail j)

theorem Decay.half (h : Decay σ b B E D) (hσ : 0 < σ) (j : Site) :
    |E j| + |D j| ≤ B j / 2 :=
  b.half (radius_le hσ j) (h.compact j) (h.tail j) (h.error j)

lemma integer_square_summable :
    Summable (fun k : ℤ => 1 / (1 + |(k : ℝ)|)^2) := by
  have hs := (summable_nat_add_iff 1).2
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide))
  apply Summable.of_nat_of_neg
  · simpa [add_comm] using hs
  · simpa [add_comm] using hs

/-- A comparison that is uniform over the fractional part. The power k
may be any integer up to m-2, including the first moment used in inversion. -/
theorem Decay.bound (h : Decay σ b B E D) (hσ : 1 ≤ σ) {k : ℕ} (hk : k+2 ≤ m)
    (j : Site) :
    B j * (1 + |loc fiveRep j|)^k ≤
      (b.M * (σ^k * (2*σ)^2)) * (1 / (1 + |(j.2 : ℝ)|)^2) := by
  have hσ0 : 0 < σ := by linarith
  have hr := radius_pos hσ0 j
  have hB := h.positive hσ0 j
  have ha := (le_div_iff₀ (by positivity : 0 < radius σ j ^ m)).mp (h.upper j)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  calc
    _ ≤ B j * (σ * radius σ j)^k * (2*σ*radius σ j)^2 := by
      gcongr
      · exact loc_bound hσ j
      · exact integer_bound hσ j
    _ = B j * (radius σ j)^(k+2) * (σ^k * (2*σ)^2) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ ≤ B j * (radius σ j)^m * (σ^k * (2*σ)^2) := by
      gcongr
      exact radius_le hσ0 j
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)

theorem Decay.weighted (h : Decay σ b B E D) (hσ : 1 ≤ σ)
    (w : FiveResidue → ℝ) (hw : ∀ u, 0 ≤ w u) (hs : Summable w)
    {k : ℕ} (hk : k+2 ≤ m) :
    Summable (fun j : Site => w j.1 * B j * (1 + |loc fiveRep j|)^k) := by
  have hσ0 : 0 < σ := by linarith
  have hM := b.Mpos
  let L := b.M * (σ^k * (2*σ)^2)
  have hprod := hs.mul_of_nonneg (integer_square_summable.mul_left L) hw
    (fun j => show 0 ≤ L * (1 / (1 + |(j : ℝ)|)^2) by unfold L; positivity)
  apply hprod.of_nonneg_of_le
  · intro j
    exact mul_nonneg (mul_nonneg (hw _) (h.positive hσ0 _).le) (by positivity)
  · intro j
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound hσ hk j) (hw _)

theorem Decay.envelope (h : Decay σ b B E D) (hσ : 1 ≤ σ)
    (w : FiveResidue → ℝ) (hw : ∀ u, 0 ≤ w u) (hs : Summable w) :
    Summable (fun j : Site => w j.1 * B j * (1 + |loc fiveRep j|)) := by
  simpa using h.weighted hσ w hw hs (k := 1) b.mlarge

def atomicWeights (w : FiveResidue → ℝ) (B E D : Site → ℝ) (j : Site) :=
  w j.1 * (B j + E j + D j)

variable {w : FiveResidue → ℝ}

theorem Decay.bracket (h : Decay σ b B E D) (hσ : 0 < σ)
    (hw : ∀ u, 0 < w u) (j : Site) :
    w j.1 * B j / 2 ≤ atomicWeights w B E D j ∧
      atomicWeights w B E D j ≤ 3 / 2 * (w j.1 * B j) := by
  have h₁ : B j / 2 ≤ B j + E j + D j := by
    linarith [h.half hσ j, neg_le_abs (E j), neg_le_abs (D j)]
  have h₂ : B j + E j + D j ≤ 3/2 * B j := by
    linarith [h.half hσ j, le_abs_self (E j), le_abs_self (D j)]
  unfold atomicWeights
  constructor
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (hw _).le
  · rw [mul_left_comm (3/2:ℝ)]
    exact mul_le_mul_of_nonneg_left h₂ (hw _).le

theorem Decay.mass_pos (h : Decay σ b B E D) (hσ : 0 < σ)
    (hw : ∀ u, 0 < w u) (j : Site) :
    0 < atomicWeights w B E D j :=
  lt_of_lt_of_le (half_pos (mul_pos (hw _) (h.positive hσ _))) (h.bracket hσ hw j).1

theorem Decay.sum_moments (h : Decay σ b B E D) (hσ : 1 ≤ σ)
    (hw : ∀ u, 0 < w u) (hs : Summable w) {k : ℕ} (hk : k+2 ≤ m) :
    Summable (fun j : Site => atomicWeights w B E D j * |loc fiveRep j|^k) := by
  have hσ0 : 0 < σ := by linarith
  apply ((h.weighted hσ w (fun i => (hw i).le) hs hk).mul_left (3/2:ℝ)).of_nonneg_of_le
  · intro j
    exact mul_nonneg (h.mass_pos hσ0 hw _).le (by positivity)
  · intro j
    rw [← mul_assoc (3/2:ℝ)]
    exact mul_le_mul (h.bracket hσ0 hw j).2
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _) (by positivity)
      (le_trans (h.mass_pos hσ0 hw j).le (h.bracket hσ0 hw j).2)

/-- Just the positive half of the integer coset forces divergence.
We compare its k-th moment with the harmonic series, where k+1 = m. -/
theorem Decay.next_not_summable (h : Decay σ b B E D) (hσ : 1 ≤ σ)
    (hw : ∀ u, 0 < w u) {k : ℕ} (hk : k+1 = m) :
    ¬ Summable (fun j : Site => atomicWeights w B E D j * |loc fiveRep j|^k) := by
  subst m
  intro hs
  have hσ0 : 0 < σ := by linarith
  obtain ⟨u, hu⟩ := fiveRep_zero
  let f := fun n : ℕ => (u, (n : ℤ))
  have hfi : Function.Injective f := by
    intro n n' hnn
    simpa [f] using hnn
  have hx (n : ℕ) : |loc fiveRep (f n)| = (n : ℝ) := by
    simp [loc, f, hu]
  have hwu := hw u
  have hc := b.cpos
  apply Real.not_summable_one_div_natCast
  apply ((hs.comp_injective hfi).mul_left (2 * 2^(k+1) / (w u * b.c))).of_nonneg_of_le
  · intro n
    positivity
  · intro n
    simp only [Function.comp_apply, hx]
    rcases eq_or_ne n 0 with hn | hn
    · have hpos := h.mass_pos hσ0 hw (f n)
      rw [hn] at *
      simp only [Nat.cast_zero, div_zero]
      positivity
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hn0 : (0:ℝ) < n := by linarith
    have hy : radius σ (f n) ≤ 2 * (n : ℝ) := by
      unfold radius
      rw [hx]
      linarith [div_le_self hn0.le hσ]
    have hbase : b.c / (2 * (n : ℝ))^(k+1) ≤ B (f n) := by
      apply le_trans _ (h.tail _)
      have hr := radius_pos hσ0 (f n)
      gcongr
    have hlow : w u * (b.c / (2 * (n : ℝ))^(k+1)) / 2 ≤ atomicWeights w B E D (f n) :=
      le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbase hwu.le) (by norm_num)) (h.bracket hσ0 hw (f n)).1
    calc
      _ = 2 * 2^(k+1) / (w u * b.c) * (w u * (b.c / (2 * (n : ℝ))^(k+1)) / 2 * (n : ℝ)^k) := by
        rw [mul_pow, pow_succ, pow_succ]
        field_simp
      _ ≤ _ := by gcongr

open scoped ENNReal

theorem mass_integral_pow {ι : Type*} {x p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (k : ℕ) :
    (∫⁻ t, ENNReal.ofReal (|t|^k) ∂massMeasure x p) =
      ∑' i, ENNReal.ofReal (p i * |x i|^k) := by
  rw [massMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  simp_rw [← ENNReal.ofReal_mul (hp _).le]

theorem mass_integrable_pow_iff {ι : Type*} {x p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (k : ℕ) :
    Integrable (fun t : ℝ => t^k) (massMeasure x p) ↔
      Summable (fun i => p i * |x i|^k) := by
  have hnon : ∀ i, 0 ≤ p i * |x i|^k := fun i => mul_nonneg (hp i).le (by positivity)
  rw [Integrable, and_iff_right (by fun_prop), hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_pow, mass_integral_pow hp]
  constructor
  · intro hf
    simpa only [ENNReal.toReal_ofReal (hnon _)] using ENNReal.summable_toReal hf.ne
  · intro hs
    rw [← ENNReal.ofReal_tsum_of_nonneg hnon hs]
    exact ENNReal.ofReal_lt_top

theorem scaled_mass_integrable_pow_iff {ι : Type*} {x p : ι → ℝ} (hp : ∀ i, 0 < p i)
    {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    Integrable (fun t : ℝ => t^k) ((massMeasure x p).map (fun t => a*t)) ↔
      Summable (fun i => p i * |x i|^k) := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop), ← mass_integrable_pow_iff hp]
  simp only [Function.comp_def, mul_pow]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero k ha)) (fun t : ℝ => t^k)

theorem cutoff_of_not_integrable {μ : Measure ℝ} {k : ℕ}
    (h : ¬ Integrable (fun t : ℝ => t^k) μ) :
    (∫⁻ t : ℝ, ENNReal.ofReal (|t|^k) ∂μ) = ⊤ := by
  rw [Integrable, and_iff_right (by fun_prop), hasFiniteIntegral_iff_norm] at h
  simpa only [Real.norm_eq_abs, abs_pow] using top_unique (not_lt.mp h)

end AbsoluteMoment.Atomic

