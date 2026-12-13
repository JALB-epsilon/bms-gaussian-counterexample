import OffAnchorSymbol

/-!
# Summing the other representatives in a class

The ordinary inverse-square tail costs at most 1500 / 5^(2d).
The tail above the next scale pays the exceptional factor, but the
ratio M/Mnext cancels it. The combined weight is at most 3000 / 5^d.
The depth choice dominates all polynomial costs in N.
-/

open Set Filter Real
open SectionSeven SectionSeven.SiteFactor SectionNine
open AtomicMellin (Sites)
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SectionFive.Scale

variable {S : Scale} {J : ℝ} {δ : S.Shift} {s : S.Signs}
variable {ℓ k : ℕ} {m : Sites 5} {i : (S.tree s).Label ℓ} {ξ : ℝ}
variable (h : S.DensityInputs J δ) (hs : S.Balanced s)


lemma surcharge_ratio (S : Scale) (ℓ : ℕ) :
    Real.exp (S.loss ℓ / 2) ≤ (5:ℝ)^S.jump ℓ := by
  have h1 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h2 : S.loss ℓ / 2 ≤ (S.jump ℓ:ℝ)*Real.log 5 := by rw [loss]; linarith
  simpa only [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 5)] using
    Real.exp_le_exp.mpr h2

lemma ordinary_prefactor (S : Scale) (ℓ : ℕ) :
    S.M ℓ ^ 2 * (1500 / ((5:ℝ)^S.H ℓ)^2) ≤ 1500 / (5:ℝ)^S.d := by
  have hm := S.M_pos ℓ
  rw [S.H_exponent,mul_pow,←mul_div_assoc]
  calc
    _ = 1500 / ((5:ℝ)^S.d)^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (le_self_pow₀ (by linarith [S.d_exp]) (by decide))

lemma exceptional_prefactor (S : Scale) (ℓ : ℕ) :
    (S.M ℓ ^ 2 * Real.exp (S.loss ℓ/2)) *
        (1500 / ((5:ℝ)^S.H ℓ * S.M (ℓ+1))) ≤ 1500 / (5:ℝ)^S.d := by
  have hm := S.M_pos ℓ
  have hn := S.M_pos (ℓ+1)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (S.surcharge_ratio ℓ) (sq_nonneg (S.M ℓ))) (by positivity)).trans_eq
  rw [S.H_exponent,S.M_ratio]
  field_simp

private def selectedWeight (q : Set (Sites 5)) : Sites 5 → ℝ :=
  q.indicator (fun m => 1 / (m.val:ℝ)^2)

private lemma selected_nonneg (q : Set (Sites 5)) (m : Sites 5) : 0 ≤ selectedWeight q m :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

private lemma selected_sum (q : Set (Sites 5)) :
    ∑' m, selectedWeight q m = ∑' m : q, 1 / (m.val.val:ℝ)^2 :=
  (tsum_subtype q (fun m => 1 / (m.val:ℝ)^2)).symm

private lemma selected_summable (q : Set (Sites 5)) : Summable (selectedWeight q) :=
  Wstar_mass.1.indicator q

theorem other_weight (S : Scale) (s : S.Signs) (i : Node S.n) :
    ∃ d : Sites 5 → ℝ, (∀ m, 0 ≤ d m) ∧ Summable d ∧
      (∑' m, d m) ≤ 3000 / (5:ℝ)^S.d ∧
      ∀ m, other (S.tree s) i m → S.offWeight i.1 m ≤ d m := by
  let q : Set (Sites 5) := {m | other (S.tree s) i m}
  let r : Set (Sites 5) := {m | other (S.tree s) i m ∧ S.exceptional i.1 m}
  let f := fun m => (S.M i.1)^2 * selectedWeight q m
  let g := fun m => ((S.M i.1)^2 * Real.exp (S.loss i.1/2)) * selectedWeight r m
  have hf (m) : 0 ≤ f m := mul_nonneg (sq_nonneg _) (selected_nonneg q m)
  have hg (m) : 0 ≤ g m := mul_nonneg (by positivity) (selected_nonneg r m)
  have hs : Summable f := (selected_summable q).mul_left _
  have ht : Summable g := (selected_summable r).mul_left _
  have hq := ((S.tree s).ordinary_weight i.1 i.2 (fun m => m ∈ q)
    (fun _ hm => hm.1.1) (fun _ hm => hm.2)).2
  have hr := ((S.tree s).exceptional_weight i.1 i.2 (fun m => m ∈ r)
    (fun _ hm => hm.1.1.1) (fun _ hm => hm.2.2)).2
  have hu : ∑' m, f m ≤ 1500 / (5:ℝ)^S.d := by
    unfold f
    rw [tsum_mul_left,selected_sum]
    exact (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans (S.ordinary_prefactor i.1)
  have hv : ∑' m, g m ≤ 1500 / (5:ℝ)^S.d := by
    unfold g
    rw [tsum_mul_left,selected_sum]
    exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans (S.exceptional_prefactor i.1)
  refine ⟨fun m => f m + g m,fun m => add_nonneg (hf m) (hg m),hs.add ht,?_,?_⟩
  · rw [hs.tsum_add ht]
    exact (add_le_add hu hv).trans_eq (by rw [←add_div]; norm_num)
  intro m hm
  rw [offWeight,surcharge]
  split_ifs with he
  · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (hf m))
    unfold g selectedWeight
    rw [Set.indicator_of_mem (show m ∈ r from ⟨hm,he⟩)]
  · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (hg m))
    unfold f selectedWeight
    rw [Set.indicator_of_mem (show m ∈ q from hm),mul_one]

def offFactor := 3000 * residualFactor

lemma offFactor_pos : 0 < offFactor := mul_pos (by norm_num) residualFactor_pos

lemma off_scale (S : Scale) :
    residualFactor * (S.N:ℝ)^13 * (3000 / (5:ℝ)^S.d) ≤ offFactor / (S.N:ℝ)^100 := by
  have hn := S.real_pos
  have hr := residualFactor_pos
  have hd : (S.N:ℝ)^113 ≤ (5:ℝ)^S.d :=
    (pow_le_pow_right₀ S.N_one (show 113 ≤ 2000 by decide)).trans S.d_power.1
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) hd) (by positivity)).trans_eq
  rw [show (S.N:ℝ)^113 = (S.N:ℝ)^100*(S.N:ℝ)^13 from pow_add _ 100 13,offFactor]
  field_simp

include h hs in
/-- All last-class representatives except the anchor. This bound also
applies to the integer equation, which needs the larger exponent 100. -/
theorem off_cost (k : ℕ) (i : Node S.n) :
    Cost k (offFactor / (S.N:ℝ)^100 * S.E k i.1) (other (S.tree s) i)
      (T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i) := by
  obtain ⟨d,hd,hsum,ht,hb⟩ := S.other_weight s i
  have hr := residualFactor_pos
  have he := S.E_pos k i.1
  let C := residualFactor * (S.N:ℝ)^13 * S.E k i.1
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨fun m => C*d m,fun m => mul_nonneg hc (hd m),hsum.mul_left C,?_,?_⟩
  · rw [hsum.tsum_mul_left]
    apply (mul_le_mul_of_nonneg_left ht hc).trans
    unfold C
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right S.off_scale he.le
  · intro m hm
    exact (off_symbol h hs k i m hm.1).mono (mul_le_mul_of_nonneg_left (hb m hm) hc)

end SectionFive.Scale
