import NineBands

/-!
# Fourth-order symbol calculus

The scale is the physical frequency K = 2^k. The local estimate for a
product also permits bounds that vary with frequency inside the band.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section

variable {k : ℕ} {D E : ℝ} {f g : Profile} {x : ℝ}

def ScaledAt (k : ℕ) (D : ℝ) (f : Profile) (x : ℝ) :=
  ∀ i : ℕ, i ≤ 4 → dyad k ^ i * ‖iteratedDeriv i f x‖ ≤ D

theorem ScaledAt.value (h : ScaledAt k D f x) : ‖f x‖ ≤ D := by
  simpa using h 0 (by decide)

theorem ScaledAt.nonneg (h : ScaledAt k D f x) : 0 ≤ D :=
  (norm_nonneg _).trans h.value

theorem ScaledAt.mono (h : ScaledAt k D f x) (hle : D ≤ E) : ScaledAt k E f x :=
  fun i hi => (h i hi).trans hle

theorem Symbol.atPoint (h : Symbol k D f) (hx : x ∈ Window k) : ScaledAt k D f x :=
  h.derivative x hx

theorem Window.center (k : ℕ) : dyad k ∈ Window k := by
  have hk := dyad_pos k
  unfold Window
  simp only [mem_setOf_eq,abs_of_pos hk]
  exact ⟨by linarith,Or.inr (by linarith)⟩

theorem Symbol.nonneg (h : Symbol k D f) : 0 ≤ D := (h.atPoint (Window.center _)).nonneg

theorem Symbol.value (h : Symbol k D f) (hx : x ∈ Window k) : ‖f x‖ ≤ D :=
  (h.atPoint hx).value

theorem Symbol.mono (h : Symbol k D f) (hle : D ≤ E) : Symbol k E f :=
  ⟨h.smooth,fun _ hx => (h.atPoint hx).mono hle⟩

theorem small_order {i : ℕ} (hi : i ≤ 4) : (i : WithTop ℕ∞) ≤ 4 :=
  WithTop.coe_le_coe.mpr (ENat.coe_le_coe.mpr hi)

theorem Symbol.const (k : ℕ) (c : ℂ) : Symbol k ‖c‖ (fun _ => c) := by
  refine ⟨contDiff_const,?_⟩
  intro x _ i _
  rw [iteratedDeriv_const]
  split_ifs with hi
  · simp [hi]
  · simp

theorem Symbol.add (h : Symbol k D f) (hg : Symbol k E g) : Symbol k (D+E) (f+g) := by
  refine ⟨h.smooth.add hg.smooth,?_⟩
  intro x hx i hi
  rw [iteratedDeriv_add (h.smooth.contDiffAt.of_le (small_order hi))
    (hg.smooth.contDiffAt.of_le (small_order hi))]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (dyad_pos k).le _)).trans
  rw [mul_add]
  exact add_le_add (h.derivative _ hx i hi) (hg.derivative _ hx i hi)

theorem Symbol.sub (h : Symbol k D f) (hg : Symbol k E g) : Symbol k (D+E) (f-g) := by
  refine ⟨h.smooth.sub hg.smooth,?_⟩
  intro x hx i hi
  rw [iteratedDeriv_sub (h.smooth.contDiffAt.of_le (small_order hi))
    (hg.smooth.contDiffAt.of_le (small_order hi))]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (dyad_pos k).le _)).trans
  rw [mul_add]
  exact add_le_add (h.derivative _ hx i hi) (hg.derivative _ hx i hi)

theorem Symbol.const_mul (h : Symbol k D f) (c : ℂ) :
    Symbol k (‖c‖*D) (fun x => c*f x) := by
  refine ⟨contDiff_const.mul h.smooth,?_⟩
  intro x hx i hi
  erw [iteratedDeriv_const_mul c (h.smooth.contDiffAt.of_le (small_order hi)),
    norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.derivative x hx i hi) (norm_nonneg _)

theorem Symbol.mul_const (h : Symbol k D f) (c : ℂ) :
    Symbol k (D*‖c‖) (fun x => f x*c) := by
  simpa only [mul_comm c, mul_comm ‖c‖] using h.const_mul c

theorem ScaledAt.mul (h : ScaledAt k D f x) (h' : ScaledAt k E g x)
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) :
    ScaledAt k (16*D*E) (f*g) x := by
  have hd := h.nonneg
  have he := h'.nonneg
  intro i hi
  erw [iteratedDeriv_mul (hf.contDiffAt.of_le (small_order hi))
      (hg.contDiffAt.of_le (small_order hi))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (dyad_pos k).le i)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ) * D * E := by
      apply Finset.sum_le_sum
      intro j hj
      have hji := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      calc
        _ = (i.choose j:ℝ) * (dyad k^j * ‖iteratedDeriv j f x‖) *
            (dyad k^(i-j) * ‖iteratedDeriv (i-j) g x‖) := by
          rw [show dyad k^i = dyad k^j * dyad k^(i-j) by rw [←pow_add,Nat.add_sub_of_le hji]]
          ring!
        _ ≤ _ := by
          have hk := dyad_pos k
          exact mul_le_mul (mul_le_mul_of_nonneg_left (h j (hji.trans hi)) (by positivity))
            (h' _ ((Nat.sub_le _ _).trans hi)) (by positivity) (by positivity)
    _ = (2:ℝ)^i * D * E := by
      rw [←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by
      gcongr
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi).trans (by norm_num)

theorem Symbol.mul (h : Symbol k D f) (h' : Symbol k E g) : Symbol k (16*D*E) (f*g) :=
  ⟨h.smooth.mul h'.smooth,fun _ hx =>
    (h.atPoint hx).mul (h'.atPoint hx) h.smooth h'.smooth⟩

theorem ScaledAt.vanish (k : ℕ) (h : f =ᶠ[𝓝 x] fun _ => (0:ℂ)) :
    ScaledAt k 0 f x := by
  intro i _
  rw [h.iteratedDeriv_eq i,iteratedDeriv_const]
  simp

#print axioms Symbol.mul

end
end SectionNine

