import NineTaper
import NineSampleBound

/-!
# The common dyadic partition and level cutoffs

All three cutoffs are dilates or differences of one smooth even function.
The derivative constants are independent of the choices of level and scale.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open AtomicMellin (Sites Units₅ step step_pos padicZ reflect rho)
open ContinuousMellin (Site Samples)
open Metric
open scoped AtomicMellin

def partition : Family
  | 0 => stretch 1
  | j+1 => fun ξ => stretch (dyad (j+1)) ξ - stretch (dyad j) ξ

def levelCut (n : ℕ → ℕ) : Family
  | 0 => stretch (3 * n 0 / 128)
  | ℓ+1 => fun ξ =>
      stretch (3 * n (ℓ+1) / 128) ξ - stretch (n (ℓ+1) / 256) ξ

def shiftCut (n : ℕ → ℕ) (ℓ : ℕ) (ξ : ℝ) : ℂ := 1 - stretchC (n ℓ / 2) ξ

theorem Window.closed (k : ℕ) : IsClosed (Window k) := by
  by_cases hk : k = 0
  · simp only [Window,hk,true_or,and_true]
    exact isClosed_le continuous_abs continuous_const
  · simp only [Window,hk,false_or,setOf_and]
    exact (isClosed_le continuous_abs continuous_const).inter
      (isClosed_le continuous_const continuous_abs)

theorem partition_symbol (k : ℕ) : Symbol k bandConstant (cutoff partition k) := by
  cases k with
  | zero =>
    exact (stretch_symbol (r:=1) (by norm_num) 0).mono
      (by unfold bandConstant;linarith [taperConstant_one])
  | succ j =>
    have he : cutoff partition (j+1) = stretchC (dyad (j+1)) - stretchC (dyad j) := by
      funext ξ
      simp only [cutoff,partition,Complex.ofReal_sub,Pi.sub_apply,stretchC]
    rw [he]
    exact (stretch_symbol ((by norm_num : (1:ℝ)/256 ≤ 1).trans (dyad_one _)) _).sub
      (stretch_symbol ((by norm_num : (1:ℝ)/256 ≤ 1).trans (dyad_one _)) _)

theorem partition_support (k : ℕ) : tsupport (cutoff partition k) ⊆ Window k := by
  apply closure_minimal _ (Window.closed _)
  intro x hx
  change cutoff partition k x ≠ 0 at hx
  cases k with
  | zero =>
    refine ⟨?_,Or.inl rfl⟩
    by_contra! h
    rw [dyad,pow_zero] at h
    apply hx
    rw [cutoff,partition,stretch_zero (by norm_num) (by linarith),Complex.ofReal_zero]
  | succ j =>
    have hd : dyad (j+1) = dyad j * 2 := by rw [dyad,dyad,pow_succ]
    have hj := dyad_pos j
    refine ⟨?_,Or.inr ?_⟩
    · by_contra! h
      apply hx
      simp only [cutoff,partition]
      rw [stretch_zero (dyad_pos _) (by linarith),
        stretch_zero hj (by linarith),sub_self,Complex.ofReal_zero]
    · by_contra! h
      apply hx
      simp only [cutoff,partition]
      rw [stretch_one (dyad_pos _) (by linarith),
        stretch_one hj (by linarith),sub_self,Complex.ofReal_zero]

theorem partition_even (k : ℕ) (x : ℝ) : partition k (-x) = partition k x := by
  cases k <;> simp [partition,stretch_even]

theorem partition_nonneg (k : ℕ) (x : ℝ) : 0 ≤ partition k x := by
  cases k with
  | zero => exact (taper_range _).1
  | succ j => exact sub_nonneg.mpr (stretch_mono (dyad_pos j) (dyad_mono (Nat.le_succ _)) _)

theorem partial_sum (x : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k+1), partition j x = stretch (dyad k) x := by
  induction k with
  | zero => simp [dyad,partition]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,partition]
    ring

theorem partition_sum (x : ℝ) : HasSum (fun k => partition k x) 1 := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1:ℝ)<2)
  have he := partial_sum x j
  rw [stretch_one (dyad_pos j) hj.le] at he
  rw [←he]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have h := not_lt.mp (fun h => hk (Finset.mem_range.mpr h))
  cases k with
  | zero => omega
  | succ k =>
    simp only [partition]
    rw [stretch_one (dyad_pos _) (hj.le.trans (dyad_mono (by omega : j ≤ k+1))),
      stretch_one (dyad_pos _) (hj.le.trans (dyad_mono (by omega : j ≤ k))),sub_self]

/-- An explicit smooth even partition of unity with uniform scaled bounds. -/
theorem partition_bands : Bands partition bandConstant :=
  ⟨bandConstant_pos.le,partition_symbol,partition_support,partition_even,partition_sum⟩

variable (n : ℕ → ℕ) (hn : ∀ ℓ, 0 < n ℓ)
include hn

theorem levelCut_symbol (ℓ k : ℕ) : Symbol k bandConstant (cutoff (levelCut n) ℓ) := by
  have h : (1:ℝ) ≤ n ℓ := by exact_mod_cast hn _
  cases ℓ with
  | zero =>
    exact (stretch_symbol (r:=3*(n 0:ℝ)/128) (by linarith) k).mono
      (by unfold bandConstant;linarith [taperConstant_one])
  | succ ℓ =>
    have he : cutoff (levelCut n) (ℓ+1) = stretchC (3*(n (ℓ+1):ℝ)/128) -
        stretchC (n (ℓ+1)/256) := by
      funext ξ
      simp only [cutoff,levelCut,Complex.ofReal_sub,Pi.sub_apply,stretchC]
    rw [he]
    exact (stretch_symbol (by linarith) k).sub (stretch_symbol (by linarith) k)

theorem levelCut_high {ℓ : ℕ} {ξ : ℝ} (hx : (n ℓ:ℝ)/32 ≤ |ξ|) :
    levelCut n ℓ ξ = 0 := by
  have h : (0:ℝ) < n ℓ := by exact_mod_cast hn _
  cases ℓ with
  | zero => exact stretch_zero (by positivity) (by linarith)
  | succ ℓ =>
    simp only [levelCut]
    rw [stretch_zero (by positivity) (by linarith),
      stretch_zero (by positivity) (by linarith),sub_self]

theorem levelCut_low {ℓ : ℕ} {ξ : ℝ} (hl : ℓ ≠ 0) (hx : |ξ| ≤ (n ℓ:ℝ)/256) :
    levelCut n ℓ ξ = 0 := by
  have h : (0:ℝ) < n ℓ := by exact_mod_cast hn _
  cases ℓ with
  | zero => contradiction
  | succ ℓ =>
    simp only [levelCut]
    rw [stretch_one (by positivity) (by linarith),stretch_one (by positivity) hx,sub_self]

theorem levelCut_one {ℓ : ℕ} {ξ : ℝ} (hL : ℓ = 0 ∨ 3*(n ℓ:ℝ)/512 ≤ |ξ|)
    (hU : |ξ| ≤ 3*(n ℓ:ℝ)/128) : levelCut n ℓ ξ = 1 := by
  have h : (0:ℝ) < n ℓ := by exact_mod_cast hn _
  cases ℓ with
  | zero => exact stretch_one (by positivity) hU
  | succ ℓ =>
    have := hL.resolve_left (Nat.succ_ne_zero _)
    simp only [levelCut]
    rw [stretch_one (by positivity) hU,stretch_zero (by positivity) (by linarith),sub_zero]

theorem shiftCut_symbol (ℓ k : ℕ) : Symbol k bandConstant (shiftCut n ℓ) := by
  have h : (1:ℝ) ≤ n ℓ := by exact_mod_cast hn _
  exact ((Symbol.const k 1).sub (stretch_symbol (r:=(n ℓ:ℝ)/2) (by linarith) k)).mono
    (by rw [norm_one];unfold bandConstant;linarith [taperConstant_one])

theorem shiftCut_zero {ℓ : ℕ} {ξ : ℝ} (hx : |ξ| ≤ (n ℓ:ℝ)/2) : shiftCut n ℓ ξ = 0 := by
  have h : (0:ℝ) < n ℓ := by exact_mod_cast hn _
  rw [shiftCut,stretchC,stretch_one (by positivity) hx,Complex.ofReal_one, sub_self]

theorem shiftCut_one {ℓ : ℕ} {ξ : ℝ} (hx : 3*(n ℓ:ℝ)/4 ≤ |ξ|) : shiftCut n ℓ ξ = 1 := by
  have h : (0:ℝ) < n ℓ := by exact_mod_cast hn _
  rw [shiftCut,stretchC,stretch_zero (by positivity) (by linarith),Complex.ofReal_zero,sub_zero]


theorem levelCut_range (ℓ : ℕ) (x : ℝ) : levelCut n ℓ x ∈ Icc 0 1 := by
  have h : (0:ℝ) < n ℓ := by exact_mod_cast hn _
  cases ℓ with
  | zero => exact taper_range _
  | succ ℓ =>
    simp only [levelCut]
    exact ⟨sub_nonneg.mpr (stretch_mono (by positivity) (by linarith) _),
      (sub_le_self _ (taper_range _).1).trans (taper_range _).2⟩

theorem levelCut_compact (ℓ : ℕ) : HasCompactSupport (levelCut n ℓ) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=-((n ℓ:ℝ)/32)) (b:=n ℓ/32))
  intro x hx
  exact levelCut_high n hn (not_lt.mp (fun hh => hx (abs_le.mp hh.le)))

omit hn in
theorem levelCut_cont (ℓ : ℕ) : Continuous (levelCut n ℓ) := by
  cases ℓ with
  | zero => exact (stretch_smooth _).continuous
  | succ ℓ => exact (stretch_smooth _).continuous.sub (stretch_smooth _).continuous

omit hn in
theorem levelCut_even (ℓ : ℕ) (x : ℝ) : levelCut n ℓ (-x) = levelCut n ℓ x := by
  cases ℓ <;> simp [levelCut,stretch_even]

/-- The sampling parameters of the paper with the explicit cutoff. -/
def schemeOfGrid (G : SectionTen.Grid (Node n)) (he : ∀ i, G.flip i = flip i) (a : ℕ → ℝ) :
    Scheme :=
  ⟨n,hn,G,he,levelCut n,levelCut_cont n,levelCut_compact n hn,levelCut_even n,a⟩

theorem scheme_cutoffs (G : SectionTen.Grid (Node n)) (he : ∀ i, G.flip i = flip i) (a : ℕ → ℝ) :
    Cutoffs (schemeOfGrid n hn G he a) bandConstant :=
  ⟨bandConstant_pos.le,levelCut_symbol n hn,
   fun _ _ hx => le_of_not_ge (fun h => hx (levelCut_high n hn h)),
   fun _ _ hl hx => le_of_not_ge (fun h => hx (levelCut_low n hn hl h))⟩

/-- Once the grid and its weighted level sum are given, the sample
estimate has no further analytic inputs. -/
theorem grid_samples (G : SectionTen.Grid (Node n)) (he : ∀ i, G.flip i = flip i) (a : ℕ → ℝ)
    {J : ℝ} (hs : Summable (fun i : Node n => sampleMass n i.1 / rho 5 J ^ G.level i)) :
    SampleBounds (schemeOfGrid n hn G he a) partition J
      (sampleConstant bandConstant bandConstant) (sampleMass n) :=
  (scheme_cutoffs n hn G he a).estimates partition_bands hs

#print axioms partition_bands
#print axioms grid_samples

end
end SectionNine

