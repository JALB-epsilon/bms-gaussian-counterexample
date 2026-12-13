import CircleWeights
import IntegerRows

/-!
# The per-level integer estimate in Section 8

At each node, split the exact sum into its anchor and the remaining
representatives. Subtract the affine model only at the anchor. After
averaging this estimate over the grid, the model contributes a single
impulse, a diagonal multiplier, and a small alias. Both signs use the
same constants.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SectionEight
open IntegerBands SignedGrid SectionSeven SectionNine
open SectionFive (Scale)
open SectionFive.Scale (dominantFactor dominantFactor_positive offFactor offFactor_pos)

variable (S : Scale) {u : Seq} {J : ℝ} {δ : S.Shift} {s : S.Signs}

def exactRow (s : S.Signs) (J : ℝ) (δ : S.Shift) (i : Node S.n) : Seq :=
  sumWithin (fun m => owner (S.tree s) m = some i)
    (T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i)

def exactGrid (s : S.Signs) (J : ℝ) (δ : S.Shift) (ℓ : ℕ) (τ : Bool) : Seq :=
  gridMean (fun r : ZMod (S.n ℓ) => exactRow S s J δ ⟨ℓ,r,τ⟩)

def exactLevel (s : S.Signs) (J : ℝ) (δ : S.Shift) (ℓ : ℕ) : Seq :=
  ∑ τ : Bool, exactGrid S s J δ ℓ τ

lemma row_bound (h : S.DensityInputs J δ) (hs : S.Balanced s)
    (hδ : Small S deltaConstant δ) (k : ℕ) (i : Node S.n) (y : ℝ) :
    ‖test partition k (exactRow S s J δ i - samples (model S δ i)) y‖ ≤
      1024*bandConstant*gridWeight S k i.1 (offFactor + TaylorFactor deltaConstant) *
        period (dyad k) y := by
  have ho := (SectionFive.Scale.off_cost h hs k i).mono (weight_small S k i.1 offFactor_pos.le)
  have ht := taylor_symbol S h hs deltaConstant_pos.le hδ k i
  have hr := period_bound partition_bands ht.nonneg ht y
  have hf := cost_period partition_bands ho y
  rw [exactRow,split_row h hs,add_sub_assoc, test_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add hf hr).trans
  rw [← gridWeight_sum]
  unfold gridWeight
  exact le_of_eq (by ring)

lemma gridMean_sub {n : ℕ} [NeZero n] (f g : ZMod n → Seq) :
    gridMean f - gridMean g = gridMean (fun r => f r - g r) := by
  funext i
  simp only [Pi.sub_apply,gridMean,mul_sub,Finset.sum_sub_distrib]

lemma grid_bound (h : S.DensityInputs J δ) (hs : S.Balanced s)
    (hδ : Small S deltaConstant δ) (k ℓ : ℕ) (τ : Bool) (y : ℝ) :
    ‖test partition k (exactGrid S s J δ ℓ τ - onGrid S δ ℓ τ) y‖ ≤
      (2048*bandConstant*(offFactor + TaylorFactor deltaConstant))/(S.N:ℝ)^30 *
        levelWeight S.n S.E k ℓ := by
  rw [exactGrid,onGrid,gridMean_sub,←gridWeight_cost]
  have hd := add_nonneg offFactor_pos.le (TaylorFactor_pos deltaConstant).le
  exact grid_estimate partition_bands (gridWeight_nonneg S k ℓ hd)
    (fun r => row_bound S h hs hδ k ⟨ℓ,r,τ⟩) y

def signConstant : ℝ :=
  2048*bandConstant*(offFactor + TaylorFactor deltaConstant) +
  2048*bandConstant*TaylorFactor deltaConstant +
  circleConstant bandConstant*dominantFactor

lemma signConstant_pos : 0 < signConstant := by
  have := offFactor_pos
  have := TaylorFactor_pos deltaConstant
  have := bandConstant_pos
  have := dominantFactor_positive
  unfold signConstant circleConstant
  positivity

lemma sign_bound (hu : u ∈ admissible partition (1/(S.N:ℝ)^20))
    (h : S.DensityInputs J (displacement S u)) (hs : S.Balanced s)
    (hδ : Small S deltaConstant (displacement S u)) (k ℓ : ℕ) (τ : Bool) (y : ℝ) :
    ‖test partition k (exactGrid S s J (displacement S u) ℓ τ -
      atZero S ℓ τ - uncut S u ℓ τ) y‖ ≤
        signConstant/(S.N:ℝ)^30 * levelWeight S.n S.E k ℓ := by
  have hg := grid_bound S h hs hδ k ℓ τ y
  have ha := alias_bound S h k ℓ τ y
  have hd := diagonal_bound S h hu k ℓ τ y
  let v := exactGrid S s J (displacement S u) ℓ τ
  have he : v - atZero S ℓ τ - uncut S u ℓ τ =
      v - onGrid S (displacement S u) ℓ τ + aliases S (displacement S u) ℓ τ +
        (diagonal S u ℓ τ - uncut S u ℓ τ) := by
    rw [main_alias_split S hu.1]
    abel
  rw [he,test_add,test_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add hg ha)) hd).trans
  unfold signConstant
  exact le_of_eq (by ring)

theorem level_bound (hu : u ∈ admissible partition (1/(S.N:ℝ)^20))
    (h : S.DensityInputs J (displacement S u)) (hs : S.Balanced s)
    (hδ : Small S deltaConstant (displacement S u)) (k : ℕ) (y : ℝ) (ℓ : ℕ) :
    ‖test partition k (exactLevel S s J (displacement S u) ℓ -
      modelImpulse S ℓ - mainLinear S u ℓ) y‖ ≤
        (2*signConstant)/(S.N:ℝ)^30 * levelWeight S.n S.E k ℓ := by
  have he : modelImpulse S ℓ = atZero S ℓ true + atZero S ℓ false := by
    funext i
    by_cases hi : i = 0 <;> simp [modelImpulse,atZero,hi]
  have hp : mainLinear S u ℓ = uncut S u ℓ true + uncut S u ℓ false := by
    funext i
    simp only [mainLinear,uncut,Pi.add_apply,Fintype.sum_bool]
  let F := exactGrid S s J (displacement S u) ℓ
  have hr : exactLevel S s J (displacement S u) ℓ - modelImpulse S ℓ - mainLinear S u ℓ =
      (F true - atZero S ℓ true - uncut S u ℓ true) +
      (F false - atZero S ℓ false - uncut S u ℓ false) := by
    rw [he,hp,exactLevel,Fintype.sum_bool]
    unfold F
    abel
  rw [hr,test_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (sign_bound S hu h hs hδ k ℓ true y)
    (sign_bound S hu h hs hδ k ℓ false y)).trans
  exact le_of_eq (by ring)

theorem level_sum (h : S.DensityInputs J δ) (hs : S.Balanced s) (i : ℤ) :
    HasSum (fun ℓ => exactLevel S s J δ ℓ i)
      (normalized J S.U (envelope S.W S.v) (S.eta s J δ) i - outsideSum S s J δ i) := by
  simp only [exactLevel,Finset.sum_apply]
  exact regroup h hs i

#print axioms level_bound
#print axioms level_sum
end SectionEight
