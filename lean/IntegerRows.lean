import IntegerRegroup

/-!
# Contributions within one last class

At a fixed node the selected site belongs to the inner class and hence
to the last class. Separate this single term for the Taylor expansion.
The other terms retain exactly the predicate used in the cost estimate.
-/
noncomputable section
namespace SectionSeven
open Set SectionNine IntegerBands
open SectionFive (Scale)
open SectionSix (Tree)
open ContinuousMellin (Site)
open scoped AtomicMellin

lemma split_class (t : Tree) (i : Node t.n) {f : Site → Profile}
    (hf : ∀ k : ℤ, Summable (fun m => f m k)) :
    sumWithin (fun m => owner t m = some i) f =
      sumWithin (other t i) f + samples (f (t.grid.anchor i)) := by
  classical
  have ha : owner t (t.grid.anchor i) = some i :=
    owner_inner t (by simp [SectionTen.Grid.hits])
  funext k
  have hc := (hf k).indicator {m | owner t m = some i}
  rw [Pi.add_apply,add_comm,sumWithin,hc.tsum_eq_add_tsum_ite (t.grid.anchor i),
    Set.indicator_of_mem (show t.grid.anchor i ∈ {m | owner t m = some i} from ha),
    samples,sumWithin]
  congr 1
  apply tsum_congr
  intro m
  by_cases he : m = t.grid.anchor i
  · simp [Set.indicator,other,he]
  · simp [Set.indicator,other,he,owner_some]

/-- Each normalized grid row is the sum of its remaining representatives
and the integer samples at the chosen site. -/
theorem split_row {S : Scale} {s : S.Signs} {J : ℝ} {δ : S.Shift}
    (h : S.DensityInputs J δ) (hs : S.Balanced s) (i : Node S.n) :
    sumWithin (fun m => owner (S.tree s) m = some i)
      (T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i) =
    sumWithin (other (S.tree s) i)
      (T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i) +
    samples (T (S.eta s J δ) J S.U (envelope S.W S.v) (sampling (S.tree s) S.v) i
      ((S.tree s).grid.anchor i)) :=
  split_class (S.tree s) i (fun k => T_summable h hs i k)

#print axioms split_row
end SectionSeven
