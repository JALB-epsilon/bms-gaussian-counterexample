import SiteTree

/-!
# Inverse squares of other representatives in a residue class

After removing the anchor the distance to zero is at least half a period.
A telescoping series controls all representatives beyond any positive
threshold. We apply it both at half a period and at one tenth of the
next site scale. These are the two weight estimates of Sections 6 and 7.
-/

open Set Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionSix


private def telescoping (R : ℝ) (i : ℤ) :=
  1 / (|(i:ℝ)| + R) - 1 / (|(i:ℝ)| + R + 1)

private lemma telescoping_eq {R : ℝ} (hR : 0 < R) (i : ℤ) :
    telescoping R i = 1 / ((|(i:ℝ)| + R) * (|(i:ℝ)| + R + 1)) := by
  unfold telescoping
  field_simp
  ring

private lemma telescoping_nonneg {R : ℝ} (hR : 0 < R) (i : ℤ) :
    0 ≤ telescoping R i := by
  rw [telescoping_eq hR]
  positivity

private lemma telescoping_sum {R : ℝ} (hR : 0 < R) :
    HasSum (telescoping R) (1/R + 1/R - telescoping R 0) := by
  have ht : HasSum (fun i : ℕ => telescoping R i) (1/R) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => telescoping_nonneg hR i)]
    have ht : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + R)) atTop (𝓝 0) :=
      by
        simp only [one_div]
        exact tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ R tendsto_natCast_atTop_atTop)
    have he (n : ℕ) : ∑ i ∈ Finset.range n, telescoping R i = 1/R - 1/((n:ℝ)+R) := by
      convert Finset.sum_range_sub' (fun i : ℕ => 1/((i:ℝ)+R)) n using 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [telescoping,abs_of_nonneg,add_right_comm]
      · simp
    simp_rw [he]
    simpa using tendsto_const_nhds (x := 1/R) |>.sub ht
  apply HasSum.of_nat_of_neg ht
  simpa [telescoping] using ht

/-- A translated integer lattice tail, valid for any selected subset.
Here P is the period and a is the cutoff in absolute value. -/
theorem inverseSquare_tail {ι : Type*} (m : ι → ℝ) (j : ι → ℤ)
    (hinj : Function.Injective j) {P a : ℝ} (hP : 0 < P) (ha : 0 < a)
    (hj : ∀ i, P * |(j i:ℝ)| ≤ 2 * |m i|)
    (hm : ∀ i, P ≤ 2 * |m i|) (hcut : ∀ i, a ≤ |m i|) :
    Summable (fun i => 1 / (m i)^2) ∧ (∑' i, 1 / (m i)^2) ≤ 30 / (P*a) := by
  let R := a/P
  have hR : 0 < R := div_pos ha hP
  let f := fun t : ℤ => 15 / P^2 * telescoping R t
  have hsum := (telescoping_sum hR).mul_left (15 / P^2)
  have hnonneg (t : ℤ) : 0 ≤ f t :=
    mul_nonneg (by positivity) (telescoping_nonneg hR _)
  have hbound (i : ι) : 1 / (m i)^2 ≤ f (j i) := by
    have hmi := ha.trans_le (hcut i)
    have hmi' : 0 < (m i)^2 := sq_pos_of_ne_zero (abs_pos.mp hmi)
    have h1 : P * (|(j i:ℝ)| + R) ≤ 3 * |m i| := by
      rw [mul_add,show P*R=a from mul_div_cancel₀ _ hP.ne']
      linarith [hj i,hcut i]
    have h2 : P * (|(j i:ℝ)| + R + 1) ≤ 5 * |m i| := by
      rw [mul_add,mul_one]
      linarith [hm i]
    have hh := mul_le_mul h1 h2 (by positivity) (by positivity)
    dsimp only [f]
    rw [telescoping_eq hR]
    field_simp
    apply (div_le_iff₀ hmi').mpr
    nlinarith only [hh,sq_abs (m i)]
  have hs := Summable.of_nonneg_of_le (fun i => by positivity) hbound
    (hsum.summable.comp_injective hinj)
  refine ⟨hs,(hs.tsum_le_tsum_of_inj j hinj (fun t _ => hnonneg t) hbound
    hsum.summable).trans ?_⟩
  rw [hsum.tsum_eq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (telescoping_nonneg hR 0)) (by positivity))
  dsimp [R]
  field_simp
  norm_num


namespace Tree

variable (T : Tree) (ℓ : ℕ) (i : T.Label ℓ) (q : Sites 5 → Prop)

private lemma rep_period (m : Sites 5) (hout : T.outer ℓ i m) (hne : m ≠ T.anchor ℓ i) :
    (5:ℝ)^(T.H ℓ-1) ≤ 2 * |(m.val:ℝ)| ∧
    |(m.val:ℝ) - (T.anchor ℓ i).val| ≤ 2 * |(m.val:ℝ)| := by
  have h := agree.abs_large hout hne
  have ht := abs_sub (m.val:ℝ) ((T.anchor ℓ i).val:ℝ)
  constructor <;> linarith [(T.anchor_size ℓ i).2,T.light ℓ]

private lemma rep_bound (hout : ∀ m, q m → T.outer ℓ i m)
    (hne : ∀ m, q m → m ≠ T.anchor ℓ i) {a : ℝ} (ha : 0 < a)
    (hcut : ∀ m, q m → a ≤ |(m.val:ℝ)|) :
    Summable (fun m : {m : Sites 5 // q m} => 1 / (m.val.val:ℝ)^2) ∧
    (∑' m : {m : Sites 5 // q m}, 1 / (m.val.val:ℝ)^2) ≤ 30 / ((5:ℝ)^(T.H ℓ-1)*a) := by
  let j (m : {m : Sites 5 // q m}) : ℤ :=
    (m.val.val - (T.anchor ℓ i).val) / 5^(T.H ℓ-1)
  have hj (m : {m : Sites 5 // q m}) :
      m.val.val - (T.anchor ℓ i).val = 5^(T.H ℓ-1)*j m :=
    (Int.mul_ediv_cancel' (hout m.val m.property)).symm
  have hinj : Function.Injective j := by
    intro m m' he
    have h := hj m
    rw [he,← hj m'] at h
    exact Subtype.ext (Subtype.ext (sub_left_inj.mp h))
  refine inverseSquare_tail (fun m : {m : Sites 5 // q m} => (m.val.val:ℝ)) j hinj
    (P := (5:ℝ)^(T.H ℓ-1)) (by positivity) ha ?_
    (fun m => (T.rep_period ℓ i _ (hout m m.property) (hne m m.property)).1)
    (fun m => hcut m m.property)
  intro m
  have he : (m.val.val:ℝ) - (T.anchor ℓ i).val = 5^(T.H ℓ-1)*(j m:ℝ) := by
    exact_mod_cast hj m
  have hb := (T.rep_period ℓ i _ (hout m m.property) (hne m m.property)).2
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < (5:ℝ)^(T.H ℓ-1))] at hb
  exact hb

/-- The ordinary weight bound on an arbitrary subset excluding the anchor. -/
theorem ordinary_weight (hout : ∀ m, q m → T.outer ℓ i m)
    (hne : ∀ m, q m → m ≠ T.anchor ℓ i) :
    Summable (fun m : {m : Sites 5 // q m} => 1 / (m.val.val:ℝ)^2) ∧
    (∑' m : {m : Sites 5 // q m}, 1 / (m.val.val:ℝ)^2) ≤ 1500 / ((5:ℝ)^T.H ℓ)^2 := by
  obtain ⟨hs,h⟩ := T.rep_bound ℓ i q hout hne (a := 5^(T.H ℓ-1)/2) (by positivity)
    (fun m hm => by linarith [(T.rep_period ℓ i m (hout _ hm) (hne _ hm)).1])
  refine ⟨hs,h.trans_eq ?_⟩
  have he : (5:ℝ)^T.H ℓ = 5^(T.H ℓ-1)*5 := by
    rw [← pow_succ,Nat.sub_add_cancel (by have := T.first ℓ; omega)]
  rw [he]
  field_simp
  ring

/-- The exceptional weight bound on representatives of size at least Mnext/10. -/
theorem exceptional_weight (hout : ∀ m, q m → T.outer ℓ i m)
    (hcut : ∀ m, q m → T.M (ℓ+1)/10 ≤ |(m.val:ℝ)|) :
    Summable (fun m : {m : Sites 5 // q m} => 1 / (m.val.val:ℝ)^2) ∧
    (∑' m : {m : Sites 5 // q m}, 1 / (m.val.val:ℝ)^2) ≤
      1500 / (5^T.H ℓ * T.M (ℓ+1)) := by
  have hM := T.positive (ℓ+1)
  have hne (m : Sites 5) (hm : q m) : m ≠ T.anchor ℓ i := by
    rintro rfl
    exact (T.anchor_small (Nat.lt_succ_self ℓ) i).not_ge (hcut _ hm)
  obtain ⟨hs,h⟩ := T.rep_bound ℓ i q hout hne (by positivity) hcut
  refine ⟨hs,h.trans_eq ?_⟩
  have he : (5:ℝ)^T.H ℓ = 5^(T.H ℓ-1)*5 := by
    rw [← pow_succ,Nat.sub_add_cancel (by have := T.first ℓ; omega)]
  rw [he]
  field_simp
  ring

end Tree

end SectionSix
