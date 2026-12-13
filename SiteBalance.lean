import SiteNet

/-!
# Simultaneous sine control and the final sites

Group the early trigonometric terms by root. Each group contains at
most four terms. A single choice of root signs controls every mesh
point on all three grids. The sine net extends this bound to the line.
-/

open Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

variable (S : Scale)


open Finset


def fiber (ℓ : ℕ) (j : ZMod (S.n 0)) :=
  Finset.univ.filter (fun i => S.root ℓ i = j)

lemma fiber_card (ℓ : ℕ) (j : ZMod (S.n 0)) : (S.fiber ℓ j).card ≤ 2^ℓ := by
  let f (i : ZMod (S.n ℓ)) := i.val % 2^ℓ
  rw [← Finset.card_range (2^ℓ)]
  apply card_le_card_of_injOn f
  · exact fun i _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  · intro i hi k hk he
    have hh := congrArg ZMod.val ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
    rw [root_val,root_val] at hh
    apply ZMod.val_injective _
    change i.val % 2^ℓ = k.val % 2^ℓ at he
    calc
      i.val = i.val % 2^ℓ + 2^ℓ*(i.val/2^ℓ) := (Nat.mod_add_div _ _).symm
      _ = k.val := by rw [hh,he,Nat.mod_add_div]

def group (X : S.Test) (j : ZMod (S.n 0)) :=
  ∑ i ∈ S.fiber X.1.val j, sine (S.vector X.1.val i) (S.meshPoint X.2)

lemma group_bound (X : S.Test) (j : ZMod (S.n 0)) : |S.group X j| ≤ 4 := by
  unfold group
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply (sum_le_card_nsmul _ _ (1:ℝ) (fun _ _ => Real.abs_sin_le_one _)).trans
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast (S.fiber_card X.1.val j).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show X.1.val ≤ 2 by omega))

lemma group_sum (s : S.Signs) (X : S.Test) :
    ∑ j, sign (s j) * S.group X j =
      ∑ i, sign (s (S.root X.1.val i))*sine (S.vector X.1.val i) (S.meshPoint X.2) := by
  rw [← sum_fiberwise univ (S.root X.1.val)]
  apply sum_congr rfl
  intro j _
  rw [group,fiber,mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

private lemma sine_signed (s : S.Signs) {ℓ : ℕ} (hℓ : ℓ ≤ 2) (i : ZMod (S.n ℓ)) (θ : ℝ) :
    Real.sin (2*π*((S.tree s).site ℓ i).val*θ) =
      sign (s (S.root ℓ i))*sine (S.vector ℓ i) (S.point θ) := by
  rw [vector_exact _ hℓ]
  change Real.sin (2*π*((S.levels s ℓ).site i).val*θ) = _
  rw [levels_initial _ _ hℓ]
  change Real.sin (2*π*(S.initialSite s ℓ i).val*θ) = _
  unfold initialSite
  cases h : s (S.root ℓ i)
  · change Real.sin (2*π*((-S.seed ℓ i:ℤ):ℝ)*θ) = -1 * _
    rw [Int.cast_neg,mul_neg,neg_mul,Real.sin_neg,neg_one_mul]
  · rw [sign,if_pos rfl,one_mul]
    rfl

private lemma near_net (s : S.Signs) {ℓ : ℕ} (hℓ : ℓ ≤ 2) (θ : ℝ) :
    |(∑ i, Real.sin (2*π*((S.tree s).site ℓ i).val*θ)) -
      ∑ j, sign (s j)*S.group (⟨ℓ,by omega⟩,S.roundPoint (S.point θ)) j| ≤ 1 := by
  rw [S.group_sum]
  change |(∑ i : ZMod (S.n ℓ), Real.sin (2*π*((S.tree s).site ℓ i).val*θ)) -
      ∑ i : ZMod (S.n ℓ), sign (s (S.root ℓ i)) *
        sine (S.vector ℓ i) (S.meshPoint (S.roundPoint (S.point θ)))| ≤ _
  rw [← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (1/(4*(S.N:ℝ))) ?_).trans ?_
  · intro i _
    rw [sine_signed _ _ hℓ,← mul_sub,abs_mul,abs_sign,one_mul]
    exact S.sine_error _ (S.vector_small ℓ i)
  · have hp := S.real_pos
    rw [card_univ,ZMod.card,nsmul_eq_mul,mul_one_div,div_le_one (by positivity)]
    exact_mod_cast S.n_early hℓ

/-- Simultaneous uniform sine estimate. The constant is independent
of the choice of scale, the return exponent and the frequency. -/
def Balanced (s : S.Signs) := ∀ ℓ ≤ 2, ∀ θ : ℝ,
    |∑ i, Real.sin (2*π*((S.tree s).site ℓ i).val*θ)| ≤
      6023 * √((S.N:ℝ)*Real.log S.N)

theorem balanced : ∃ s : S.Signs, S.Balanced s := by
  have hroot : Fintype.card (ZMod (S.n 0)) = S.N := by rw [ZMod.card,n_zero]
  obtain ⟨s,hs⟩ := choose_signs S.group S.group_bound (by have := S.large; omega)
    hroot S.card_test
  have h2 := log_two_lower
  have hL : Real.log 2 ≤ Real.log S.N :=
    Real.log_le_log (by norm_num) (by linarith [S.real_large])
  have hr : 1 ≤ √((S.N:ℝ)*Real.log S.N) := by
    rw [Real.le_sqrt zero_le_one (mul_nonneg S.real_pos.le S.log_pos.le)]
    nlinarith [S.real_large]
  refine ⟨s,?_⟩
  intro ℓ hℓ θ
  have h₁ := S.near_net s hℓ θ
  have h₂ := hs (⟨ℓ,by omega⟩,S.roundPoint (S.point θ))
  have bound := (abs_sub_abs_le_abs_sub _ _).trans h₁
  push_cast at h₂
  linarith

end SectionFive.Scale
