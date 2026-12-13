import OtherTails

/-!
# Mixed displacements at the last occupied level

The parameter c comes from the partial response of a layer. We compare
the full rate with the exponential at the mixed displacement. The slope
terms cancel, leaving a quadratic error even on arbitrarily fine grids.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitDensity SectionSix.Tree
open AtomicMellin (Sites rho Units₅ step padicZ displacement)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)

def mixed (δ : S.Shift) (ℓ : ℕ) (r : ZMod (S.n ℓ)) (c : ℝ) :=
  S.fromParent δ ℓ r + (c:ℂ) * S.gap δ ℓ r

def mixCost (ℓ : ℕ) (m : Sites 5) (c : ℝ) :=
  (1-c)*S.mixingError ℓ + 2/(S.n ℓ:ℝ) + S.reserveTail ℓ m

lemma paired_norm (z : ℂ) (b : Bool) : ‖SectionSix.paired z b‖ = ‖z‖ := by cases b <;> simp [SectionSix.paired]

lemma paired_re (z : ℂ) (b : Bool) : (SectionSix.paired z b).re = z.re := by cases b <;> simp [SectionSix.paired]

lemma paired_im (z : ℂ) (b : Bool) : |(SectionSix.paired z b).im| = |z.im| := by cases b <;> simp [SectionSix.paired]

lemma parent_paired (s : S.Signs) (δ : S.Shift) (ℓ : ℕ) (i : (S.tree s).Label ℓ) :
    (S.tree s).previous (S.prescribed S.U S.v δ) ℓ i = SectionSix.paired (S.fromParent δ ℓ i.1) i.2 := by
  cases ℓ with
  | zero => simp [previous,fromParent,SectionSix.paired]
  | succ ℓ => rfl

lemma mixingError_small (ℓ : ℕ) : 0 ≤ S.mixingError ℓ ∧ S.mixingError ℓ ≤ 1/100 := by
  unfold mixingError
  split
  · exact ⟨(S.earlyError_pos ℓ).le,S.earlyError_le ℓ⟩
  norm_num

namespace DensityInputs
variable {S : Scale} {J : ℝ} {δ : S.Shift} {s : S.Signs} (h : S.DensityInputs J δ)
local notation "Nₛ" => (S.N:ℝ)
local notation "pₛ" => step 5 J
local notation "Hₛ" => S.prescribed S.U S.v δ
include h

lemma quadratic (ℓ : ℕ) (i : ZMod (S.n ℓ)) :
    4*pₛ*‖S.gap δ ℓ i‖^2 ≤ 1/(S.n ℓ:ℝ) := by
  have hp := h.step_pos
  have hn : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos _)
  by_cases hℓ : ℓ ≤ 2
  · refine le_trans (b:=4*pₛ*(8*Nₛ)^2) ?_ ?_
    · gcongr
      exact h.gap_size _ _
    apply le_trans _ (one_div_le_one_div_of_le hn
      (show (S.n ℓ:ℝ) ≤ 4*Nₛ by exact_mod_cast S.n_early hℓ))
    rw [le_div_iff₀ (by have := S.real_pos; positivity)]
    linarith [h.step_small]
  refine le_trans (b:=4*pₛ*(4*(S.n ℓ:ℝ)^(-(79/100):ℝ))^2) ?_ ?_
  · gcongr
    exact h.late_gap (by omega) i
  rw [mul_pow,← Real.rpow_mul_natCast hn.le,one_div,← Real.rpow_neg_one]
  rw [← mul_assoc]
  apply le_trans (mul_le_of_le_one_left (by positivity)
    (by linarith [h.step_tiny] : 4*pₛ*4^2 ≤ 1))
  exact Real.rpow_le_rpow_of_exponent_le (S.n_one ℓ) (by norm_num)

lemma scaled_mixed (ℓ : ℕ) (i : ZMod (S.n ℓ)) {c : ℝ} (hc : |c| ≤ 1) :
    pₛ*‖S.mixed δ ℓ i c‖ ≤ 1/16 := by
  have he : ‖S.mixed δ ℓ i c‖ ≤ 12*Nₛ := by
    rw [mixed]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    linarith [mul_le_of_le_one_left (norm_nonneg (S.gap δ ℓ i)) hc,
      h.gap_size ℓ i,h.parent_size ℓ i]
  apply (mul_le_mul_of_nonneg_left he h.step_pos.le).trans
  linarith [h.step_linear]

lemma mixCost_small (ℓ : ℕ) (m : Sites 5) {c : ℝ} (hc : -(1/4) ≤ c) :
    pₛ * S.mixCost ℓ m c ≤ 1/8 := by
  have hx := mul_le_mul_of_nonneg_right
    (show 1-c ≤ 5/4 by linarith) (S.mixingError_small ℓ).1
  have hu := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) zero_lt_one (S.n_one ℓ)
  have he : S.mixCost ℓ m c ≤ 3 := by
    rw [mixCost]
    have hd := hx.trans (mul_le_mul_of_nonneg_left (S.mixingError_small ℓ).2 (by norm_num))
    exact (add_le_add (add_le_add hd hu) (h.reserve_bounds ℓ m).2.1).trans (by norm_num)
  linarith [mul_le_mul_of_nonneg_left he h.step_pos.le,h.step_tiny]

lemma paired_mixing (s : S.Signs) (ℓ : ℕ) (i : (S.tree s).Label ℓ) {c : ℝ} (hc : |c| ≤ 1) :
    ‖targetRate J ((S.tree s).previous Hₛ ℓ i) + (c:ℂ)*S.rateChange s J δ ℓ i -
      targetRate J (SectionSix.paired (S.mixed δ ℓ i.1 c) i.2)‖ ≤ 1/(S.n ℓ:ℝ) := by
  rw [S.parent_paired]
  rcases i with ⟨r,b⟩
  have he := (Rate.mixing h.J_pos h.step_le (h.scaled_parent ℓ r)
    (h.scaled_gap ℓ r) hc).trans (h.quadratic ℓ r)
  rw [← S.positive_change s J δ ℓ r] at he
  cases b
  · erw [S.rateChange_flip s J δ ℓ r]
    simp only [SectionSix.paired,Bool.false_eq_true,if_false,targetRate_conj]
    simpa only [mixed,map_add,map_mul,map_sub,Complex.conj_ofReal,Complex.norm_conj] using
      (show ‖conj (targetRate J (S.fromParent δ ℓ r) + (c:ℂ)*S.rateChange s J δ ℓ (r,true)
         - targetRate J (S.mixed δ ℓ r c))‖ ≤ 1/(S.n ℓ:ℝ) by rw [Complex.norm_conj]; exact he)
  exact he

/-- The error retains the factor 1−c and separates the exceptional tail.
This exact dependence is used to control the imaginary part. -/
theorem other_mixed (hs : S.Balanced s) {m : Sites 5} {ℓ : ℕ} {i : (S.tree s).Label ℓ}
    (hm : (S.tree s).Last ℓ i m) :
    ∃ c : ℝ, -(1/4) ≤ c ∧ -S.negLimit ℓ ≤ c ∧ c ≤ 1 ∧
      ‖S.displacementAt s J δ m - SectionSix.paired (S.mixed δ ℓ i.1 c) i.2‖ ≤ 3*S.mixCost ℓ m c := by
  obtain ⟨c,hc,hl,hu,hr⟩ := (h.localized hs ℓ).outer i m hm.1
  have hb : |c| ≤ 1 := abs_le.mpr ⟨by linarith,hu⟩
  refine ⟨c,hc,hl,hu,?_⟩
  let z := SectionSix.paired (S.mixed δ ℓ i.1 c) i.2
  have hz : pₛ*‖z‖ ≤ 1/16 := by unfold z; rw [paired_norm]; exact h.scaled_mixed ℓ i.1 hb
  apply Rate.invert h.J_pos h.step_le hz _ (h.mixCost_small ℓ m hc)
  rw [eta,(h.realization hs).rate_last ℓ i m hm.1]
  let A := targetRate J ((S.tree s).previous Hₛ ℓ i)
  let B := (c:ℂ) * S.rateChange s J δ ℓ i
  let F := S.additions s J δ m
  change ‖A + F ℓ + (∑' k, F (k+(ℓ+1))) - targetRate J z‖ ≤ _
  rw [show A + F ℓ + (∑' k, F (k+(ℓ+1))) - targetRate J z =
    ((A + B - targetRate J z) + (F ℓ - B)) + (∑' k, F (k+(ℓ+1))) by ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  have ha : ‖A + B - targetRate J z‖ ≤ 1/(S.n ℓ:ℝ) := h.paired_mixing s ℓ i hb
  have hx : ‖F ℓ - B‖ ≤ (1-c)*S.mixingError ℓ := hr
  apply (add_le_add (add_le_add ha hx) (h.last_tail hs hm)).trans_eq
  unfold mixCost
  ring

#print axioms quadratic
#print axioms other_mixed
end DensityInputs
end SectionFive.Scale
