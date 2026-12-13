import SiteGeometry

/-!
# Separation of the early digits

The logarithmic grid has minimal gap comparable with N⁻¹ during its
first three levels. The approximation errors are much smaller. Hence
all signed labels and zero are separated in the ordinary real metric.
Their residue classes at depth H−1 are also disjoint.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)



variable {ℓ : ℕ}

lemma signed_abs (a : Sites 5) (s : Bool) :
    |((signed a s).val:ℝ)| = |(a.val:ℝ)| := by
  cases s <;> simp [signed, AtomicMellin.reflect]

private lemma x_gap (hℓ : ℓ ≤ 2) {i j : ZMod (S.n ℓ)} (h : i.val < j.val) :
    1/(4*(S.N:ℝ)) ≤ S.x ℓ j - S.x ℓ i := by
  have hn : 0 < (S.n ℓ:ℝ) := Nat.cast_pos.mpr (S.n_pos ℓ)
  have hv : (1:ℝ) ≤ (j.val:ℝ) - i.val := by
    rw [le_sub_iff_add_le']
    exact_mod_cast h
  have hu : (S.n ℓ:ℝ) ≤ 4*S.N := by exact_mod_cast S.n_early hℓ
  rw [x,x,← sub_div]
  exact (one_div_le_one_div_of_le hn hu).trans (div_le_div_of_nonneg_right hv hn.le)

private lemma frac_gap (hℓ : ℓ ≤ 2) {i j : ZMod (S.n ℓ)} (h : i.val < j.val) :
    1/(40*(S.N:ℝ)) ≤ S.frac ℓ i - S.frac ℓ j := by
  have hN := S.real_pos
  have hL : 1/2 ≤ Real.log 5 :=
    log_two_lower.trans (Real.log_le_log (by norm_num) (by norm_num))
  have hx := S.x_gap hℓ h
  have hf := (S.frac_bound ℓ j).1
  have he : S.frac ℓ i = S.frac ℓ j * Real.exp (Real.log 5 * (S.x ℓ j - S.x ℓ i)) := by
    rw [frac,frac,Real.rpow_def_of_pos (by norm_num),Real.rpow_def_of_pos (by norm_num),
      ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (1/5:ℝ) * (1/2 * (1/(4*S.N))) := by ring
    _ ≤ S.frac ℓ j * (Real.log 5 * (S.x ℓ j - S.x ℓ i)) :=
      mul_le_mul hf (mul_le_mul hL hx (by positivity) (by linarith))
        (by positivity) (by linarith)
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (Real.log 5 * (S.x ℓ j-S.x ℓ i)))
        (show 0 ≤ S.frac ℓ j by linarith)
      linarith

private lemma ordinary_gap (hℓ : ℓ ≤ 2) {i j : ZMod (S.n ℓ)} (h : i.val < j.val)
    {a b : ℤ} (ha : S.Near ℓ i a) (hb : S.Near ℓ j b) :
    S.M ℓ / (100*S.N) ≤ |(a:ℝ)| - |(b:ℝ)| := by
  have hM := S.M_pos ℓ
  have hN := S.real_pos
  have ht := mul_le_mul_of_nonneg_left (S.frac_gap hℓ h) hM.le
  have h₁ := (abs_le.mp (ha.trans (S.tol ℓ))).1
  have h₂ := (abs_le.mp (hb.trans (S.tol ℓ))).2
  unfold target at h₁ h₂
  have he : S.M ℓ / (100*S.N) + S.M ℓ / (1000*S.N) + S.M ℓ / (1000*S.N) ≤
      S.M ℓ * (1/(40*S.N)) := by
    field_simp
    norm_num
  linarith

lemma absolute_gap (hℓ : ℓ ≤ 2) {i j : ZMod (S.n ℓ)} (h : i ≠ j)
    {a b : ℤ} (ha : S.Near ℓ i a) (hb : S.Near ℓ j b) :
    S.M ℓ / (100*S.N) ≤ |(a:ℝ) - b| := by
  rcases lt_or_gt_of_ne (mt (ZMod.val_injective _).eq_iff.mp h) with hlt | hgt
  · exact (S.ordinary_gap hℓ hlt ha hb).trans (abs_sub_abs_le_abs_sub _ _)
  · rw [abs_sub_comm]
    exact (S.ordinary_gap hℓ hgt hb ha).trans (abs_sub_abs_le_abs_sub _ _)

/-- The restriction to levels zero through two is essential for a
spacing estimate of order M/N. -/
theorem early_gap (hℓ : ℓ ≤ 2) (a : ZMod (S.n ℓ) → Sites 5)
    (ha : ∀ i, S.Near ℓ i (a i).val)
    (i j : ZMod (S.n ℓ) × Bool) (h : i ≠ j) :
    S.M ℓ / (100*S.N) ≤ |((signed (a i.1) i.2).val:ℝ) - (signed (a j.1) j.2).val| := by
  rcases i with ⟨i,s⟩
  rcases j with ⟨j,t⟩
  by_cases hi : i = j
  · subst j
    have hm := (S.size (ha i)).1
    have ht : S.M ℓ / (100*S.N) ≤ S.M ℓ/6 :=
      div_le_div_of_nonneg_left (S.M_pos _).le (by norm_num) (by linarith [S.real_large])
    cases s <;> cases t <;> try exact (h rfl).elim
    · change _ ≤ |((-(a i).val:ℤ):ℝ) - (a i).val|
      rw [Int.cast_neg,show -((a i).val:ℝ) - (a i).val = -2*((a i).val:ℝ) by ring,abs_mul]
      norm_num
      linarith [abs_nonneg ((a i).val:ℝ)]
    · change _ ≤ |((a i).val:ℝ) - ((-(a i).val:ℤ):ℝ)|
      rw [Int.cast_neg,show ((a i).val:ℝ) - -((a i).val:ℝ) = 2*((a i).val:ℝ) by ring,abs_mul]
      norm_num
      linarith [abs_nonneg ((a i).val:ℝ)]
  · apply S.absolute_gap hℓ hi
    · rw [Near,signed_abs]; exact ha _
    · rw [Near,signed_abs]; exact ha _

lemma signed_injective_early (hℓ : ℓ ≤ 2) (a : ZMod (S.n ℓ) → Sites 5)
    (ha : ∀ i, S.Near ℓ i (a i).val) :
    Function.Injective (fun i : ZMod (S.n ℓ) × Bool => signed (a i.1) i.2) := by
  intro i j h
  by_contra hne
  have hs := S.early_gap hℓ a ha i j hne
  change signed (a i.1) i.2 = signed (a j.1) j.2 at h
  rw [h,sub_self,abs_zero] at hs
  exact not_lt.mpr hs (div_pos (S.M_pos _) (mul_pos (by norm_num) S.real_pos))

lemma same_of_agree {a b : Sites 5} (ha : |(a.val:ℝ)| ≤ 2*S.M ℓ)
    (hb : |(b.val:ℝ)| ≤ 2*S.M ℓ) (he : agree (S.H ℓ - 1) a b) : a = b := by
  by_contra h
  have hl := (he.abs_large h).trans (abs_sub _ _)
  linarith [S.light ℓ]

end SectionFive.Scale

