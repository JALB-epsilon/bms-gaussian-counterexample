import OtherMixing

/-!
# Displacement bounds for all other representatives

At the last level the missing fraction of the imaginary displacement
absorbs the product error. The sharper lower bound on c controls the
possibly negative initial real displacement. On later levels a direct
comparison with the local grid position costs only O(1/n).
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitDensity SectionSix.Tree
open AtomicMellin (Sites rho Units₅ step padicZ displacement)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionFive.Scale.DensityInputs
variable {S : Scale} {J : ℝ} {δ : S.Shift} {s : S.Signs} (h : S.DensityInputs J δ)
local notation "Nₛ" => (S.N:ℝ)
local notation "Hₛ" => S.prescribed S.U S.v δ

lemma absorption {t E c : ℝ} (ht : 0 ≤ t) (he : E ≤ t/100)
    (hl : -(1/4) ≤ c) (hu : c ≤ 1) : |c| * t + 3*((1-c)*E) ≤ t := by
  have hh := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)
  rcases le_total 0 c with hc|hc
  · rw [abs_of_nonneg hc]
    nlinarith
  rw [abs_of_nonpos hc]
  nlinarith

include h

lemma mixed_after (ℓ : ℕ) (r : ZMod (S.n (ℓ+1))) {c : ℝ} (hc : |c| ≤ 1) :
    ‖S.mixed δ (ℓ+1) r c -
      (↑(S.U+S.x (ℓ+1) r) - (↑(S.v ℓ+c*S.increment (ℓ+1)):ℂ)*I)‖ ≤ 5/(S.n (ℓ+1):ℝ) := by
  let j := S.parent ℓ r
  let y := S.x (ℓ+1) r - S.x ℓ j
  have hn : 0 < (S.n (ℓ+1):ℝ) := Nat.cast_pos.mpr (S.n_pos _)
  have hy : |y| ≤ 1/(S.n (ℓ+1):ℝ) := by
    unfold y j
    rw [S.x_parent,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (by omega : r.val%2 ≤ 1)) hn.le
  have hd : ‖δ ℓ j‖ ≤ 2/(S.n (ℓ+1):ℝ) := by
    apply (h.perturb_le _ _).trans_eq
    rw [S.n_succ]
    push_cast
    ring
  have he : S.mixed δ (ℓ+1) r c -
      (↑(S.U+S.x (ℓ+1) r) - (↑(S.v ℓ+c*S.increment (ℓ+1)):ℂ)*I) =
    δ ℓ j - (y:ℂ) + (c:ℂ) * (S.gap δ (ℓ+1) r + (S.increment (ℓ+1):ℂ)*I) := by
    unfold mixed
    rw [fromParent,prescribed]
    dsimp only [y,j]
    push_cast
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  apply (add_le_add (add_le_add hd hy) ((mul_le_of_le_one_left (norm_nonneg _) hc).trans
    (h.gap_error (by omega : 0 < ℓ+1) r))).trans_eq
  ring

lemma mixed_im (ℓ : ℕ) (r : ZMod (S.n ℓ)) {c : ℝ} (hl : -(1/4) ≤ c) (hu : c ≤ 1) :
    |(S.mixed δ ℓ r c).im| + 3*((1-c)*S.mixingError ℓ) ≤ S.v ℓ + 5/(S.n ℓ:ℝ) := by
  have hc : |c| ≤ 1 := abs_le.mpr ⟨by linarith,hu⟩
  cases ℓ with
  | zero =>
    have hd := (Complex.abs_im_le_norm _).trans (h.perturb_le 0 r)
    have he : S.mixingError 0 ≤ S.v 0/100 := by
      simpa [mixingError] using h.earlyError_gap (by decide : 0 ≤ 2)
    have ht := absorption (zero_le_one.trans (h.v_lower 0)) he hl hu
    have hx : (S.mixed δ 0 r c).im = c * ((δ 0 r).im - S.v 0) := by
      simp [mixed,fromParent,gap,prescribed,sub_eq_add_neg,add_comm]
    rw [hx,abs_mul]
    have hh := abs_sub (δ 0 r).im (S.v 0)
    rw [abs_of_nonneg (zero_le_one.trans (h.v_lower 0))] at hh
    have hy := mul_le_mul_of_nonneg_left hh (abs_nonneg c)
    have hz := mul_le_of_le_one_left (abs_nonneg (δ 0 r).im) hc
    have hn : 1/(S.n 0:ℝ) ≤ 5/(S.n 0:ℝ) := by gcongr; norm_num
    linarith
  | succ ℓ =>
    have hm := (Complex.abs_im_le_norm _).trans (h.mixed_after ℓ r hc)
    simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,
      Complex.I_re,mul_one,mul_zero,add_zero,zero_sub] at hm
    have he : S.mixingError (ℓ+1) ≤ S.increment (ℓ+1)/100 := by
      rw [mixingError]
      split
      · next he =>
        simpa using h.earlyError_gap he
      exact div_nonneg (h.increment_nonneg _) (by norm_num)
    have ht := absorption (h.increment_nonneg _) he hl hu
    have hx := abs_add_le (S.v ℓ) (c*S.increment (ℓ+1))
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans (h.v_lower _)),
      abs_of_nonneg (h.increment_nonneg _)] at hx
    have hz := abs_sub_abs_le_abs_sub (S.mixed δ (ℓ+1) r c).im (-(S.v ℓ+c*S.increment (ℓ+1)))
    rw [abs_neg] at hz
    rw [S.v_succ]
    linarith

lemma mixed_real_later {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ZMod (S.n ℓ)) {c : ℝ}
    (hc : |c| ≤ 1) :
    |(S.mixed δ ℓ r c).re - (S.U+S.x ℓ r)| ≤ 5/(S.n ℓ:ℝ) := by
  cases ℓ with
  | zero => omega
  | succ ℓ =>
    simpa using (Complex.abs_re_le_norm _).trans (h.mixed_after ℓ r hc)

lemma mixed_real (ℓ : ℕ) (r : ZMod (S.n ℓ)) {c : ℝ}
    (hl : -(1/4) ≤ c) (hn : -S.negLimit ℓ ≤ c) (hu : c ≤ 1) :
    S.U - 6 ≤ (S.mixed δ ℓ r c).re ∧ (S.mixed δ ℓ r c).re ≤ 6 := by
  have hc : |c| ≤ 1 := abs_le.mpr ⟨by linarith,hu⟩
  by_cases h0 : ℓ = 0
  · subst ℓ
    have hp := Real.rpow_pos_of_pos S.real_pos (1/1000:ℝ)
    have he : (S.mixed δ 0 r c).re = c*S.U + c*(S.x 0 r + (δ 0 r).re) := by
      simp [mixed,fromParent,gap,prescribed]
      ring
    have hh : |c*(S.x 0 r + (δ 0 r).re)| ≤ 2 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ?_
      have hd := (Complex.abs_re_le_norm _).trans (h.perturb_one 0 r)
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hd,S.x_nonneg 0 r,S.x_lt 0 r]
    rw [negLimit,if_pos (by decide : 0≤2)] at hn
    have hy : c*S.U ≤ 1 := by
      apply (mul_le_mul_of_nonpos_right hn h.schedule.U_neg.le).trans
      rw [neg_mul,← mul_neg,one_div,inv_mul_le_iff₀ hp,mul_one]
      exact h.schedule.U_le
    have hz := mul_le_mul_of_nonpos_right hu h.schedule.U_neg.le
    rw [he]
    constructor <;> linarith [abs_le.mp hh]
  have he := abs_le.mp (h.mixed_real_later (Nat.pos_of_ne_zero h0) r hc)
  have hx := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤5) zero_lt_one (S.n_one ℓ)
  rw [div_one] at hx
  constructor <;> linarith [S.x_nonneg ℓ r,S.x_lt ℓ r,h.schedule.U_neg]

/-- The exceptional allowance is nonzero only at the first two grids
and only above the next scale's magnitude threshold. -/
theorem other_im (hs : S.Balanced s) {m : Sites 5} {ℓ : ℕ} {i : (S.tree s).Label ℓ}
    (hm : (S.tree s).Last ℓ i m) :
    |(S.displacementAt s J δ m).im| ≤ S.v ℓ + 40/(S.n ℓ:ℝ) + S.exceptionAllowance ℓ m := by
  obtain ⟨c,hl,_,hu,he⟩ := h.other_mixed hs hm
  have hx := (Complex.abs_im_le_norm _).trans he
  rw [Complex.sub_im] at hx
  have hz := (abs_sub_abs_le_abs_sub _ _).trans hx
  rw [paired_im] at hz
  have hb := h.mixed_im ℓ i.1 hl hu
  have ht : 5/(S.n ℓ:ℝ) + 3*(2/(S.n ℓ:ℝ)) ≤ 40/(S.n ℓ:ℝ) := by
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [mixCost] at hz
  linarith [(h.reserve_bounds ℓ m).2.2]

theorem other_re_early (hs : S.Balanced s) {m : Sites 5} {ℓ : ℕ} {i : (S.tree s).Label ℓ}
    (hm : (S.tree s).Last ℓ i m) :
    S.U - 40 ≤ (S.displacementAt s J δ m).re ∧ (S.displacementAt s J δ m).re ≤ 40 := by
  obtain ⟨c,hl,hn,hu,he⟩ := h.other_mixed hs hm
  have hx := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,paired_re,mixCost] at hx
  have hb := h.mixed_real ℓ i.1 hl hn hu
  have hz := (mul_le_mul_of_nonneg_right (show 1-c ≤ 5/4 by linarith)
    (S.mixingError_small ℓ).1).trans (mul_le_mul_of_nonneg_left
      (S.mixingError_small ℓ).2 (by norm_num))
  have ht := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) zero_lt_one (S.n_one ℓ)
  have he' := (add_le_add (add_le_add hz ht) (h.reserve_bounds ℓ m).2.1)
  have hd := abs_le.mp (hx.trans (mul_le_mul_of_nonneg_left he' (by norm_num)))
  constructor <;> linarith

theorem other_re_late (hs : S.Balanced s) {m : Sites 5} {ℓ : ℕ} {i : (S.tree s).Label ℓ}
    (hm : (S.tree s).Last ℓ i m) (hℓ : 3 ≤ ℓ) :
    |(S.displacementAt s J δ m).re - (S.U+S.x ℓ i.1)| ≤ 40/(S.n ℓ:ℝ) := by
  obtain ⟨c,hl,_,hu,he⟩ := h.other_mixed hs hm
  have hc : |c| ≤ 1 := abs_le.mpr ⟨by linarith,hu⟩
  have hx := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,paired_re,mixCost,mixingError,if_neg (by omega : ¬ℓ≤2),mul_zero,zero_add,
    reserveTail,if_neg (fun ht => (by have := ht.1; omega : False)),add_zero] at hx
  refine (abs_sub_le _ (S.mixed δ ℓ i.1 c).re _).trans ?_
  apply (add_le_add hx (h.mixed_real_later (by omega : 0<ℓ) i.1 hc)).trans
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

#print axioms other_im
#print axioms other_re_early
#print axioms other_re_late
end SectionFive.Scale.DensityInputs
