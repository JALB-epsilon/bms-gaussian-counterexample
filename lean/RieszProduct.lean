import SparseSpectrum

/-!
# Riesz products on the five-adic units

The j-th batch consists of every term whose last nonzero digit has
index j. Summing the batches gives the product minus one. This
splitting permits exact integration and pointwise response bounds.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity RieszDigits SparseSpectrum
open AtomicMellin (Sites rho Units₅)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace RieszDigits.Blocks
variable {ι : Type*}
variable {a : ι → Sites 5} {M d : ℝ} {H e : ℕ}
variable (b : Blocks a M d H e)

include b in
lemma depth_pos (j : ℕ) : 0 < depthAt H e j := by
  have := b.depth
  unfold depthAt
  omega

include b in
lemma distinct (j : ℕ) : Isolated (depthAt H e j) (b.unit (n:=j)) :=
  fun _ _ h => b.unique h

include b in
lemma base_distinct : Isolated (H-1) a := by
  intro i j h
  have h' : agree (depthAt H e 0) (b.unit (i,blank ι 0)) (b.unit (j,blank ι 0)) := by
    rw [b.unit_blank,b.unit_blank]
    simpa [depthAt] using h
  exact congrArg Prod.fst (b.unique h')

variable [Fintype ι]

def batch (A : ι → ℂ) (j : ℕ) : Layer :=
  poly (depthAt H e j) (b.unit (n:=j)) (fun p => -A p.1 * coeff A p.2)

def layer (A : ι → ℂ) (q : ℕ) (γ : ℝ) : Layer :=
  fun u => ∑ j ∈ Finset.range q, (γ:ℂ) * b.batch A j u

def expansion (a : ι → Sites 5) (e H : ℕ) (A : ι → ℂ) (j : ℕ) (u : Units₅) : ℂ :=
  ∑ w : Word ι j, coeff A w * char (depthAt H e j) (-(5^e * code e a w)) u

lemma char_zero (n : ℕ) (u : Units₅) : char n 0 u = 1 := by
  simp [char, FiveConvolution.character, AbsoluteMoment.Atomic.phase]

lemma expansion_zero (a : ι → Sites 5) (e H : ℕ) (A : ι → ℂ) (u : Units₅) :
    expansion a e H A 0 u = 1 := by
  rw [expansion,Fintype.sum_unique]
  simp [coeff, code, char_zero]

lemma batch_eq (A : ι → ℂ) (j : ℕ) (u : Units₅) :
    b.batch A j u = -(poly (depthAt H e j) a A u) * expansion a e H A j u := by
  unfold batch poly expansion
  rw [Fintype.sum_prod_type,neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  change -A i * coeff A w * char _ (-((a i).val + 5^e * code e a w)) u = _
  rw [neg_add, ← char_mul]
  ring

lemma expansion_step (A : ι → ℂ) (j : ℕ) (u : Units₅) :
    expansion a e H A (j+1) u = expansion a e H A j u + b.batch A j u := by
  have hd : depthAt H e (j+1) = depthAt H e j + e := by
    simp [depthAt, Nat.add_mul, add_assoc]
  unfold expansion
  rw [← (Fin.consEquiv (fun _ : Fin (j+1) => Option ι)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_option]
  conv_lhs =>
    simp only [coeff, code, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
      Fin.tail_cons, hd, ← mul_neg, char_scale, multiplier, number, one_mul, zero_add]
  unfold batch poly
  rw [Fintype.sum_prod_type]
  simp [unit, frequency]

/-- Factor nonnegativity implies the density cost is at most γ,
independently of the number of factors. -/
theorem lower {q : ℕ} {γ : ℝ} (A : ι → ℂ) (hγ : 0 ≤ γ) (u : Units₅)
    (h : ∀ j < q, (poly (depthAt H e j) a A u).im = 0 ∧
      (poly (depthAt H e j) a A u).re ≤ 1) :
    (b.layer A q γ u).im = 0 ∧ -γ ≤ (b.layer A q γ u).re := by
  have ht : ∀ k : ℕ, b.layer A k γ u = (γ:ℂ) * (expansion a e H A k u - 1) := by
    intro k
    induction k with
    | zero => simp [layer,expansion_zero]
    | succ k ih =>
      rw [b.expansion_step, layer, Finset.sum_range_succ, ← layer, ih]
      ring
  have hp : ∀ k ≤ q, (expansion a e H A k u).im = 0 ∧ 0 ≤ (expansion a e H A k u).re := by
    intro k
    induction k with
    | zero => simp [expansion_zero]
    | succ k ih =>
      intro hk
      obtain ⟨hi,hr⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨h0,h1⟩ := h k hk
      rw [b.expansion_step, b.batch_eq]
      simp only [add_im, add_re, mul_im, mul_re, neg_im, neg_re, hi, h0]
      constructor
      · ring
      · nlinarith
  rw [ht]
  obtain ⟨hi,hr⟩ := hp q le_rfl
  simp [hi]
  nlinarith

theorem batch_continuous (A : ι → ℂ) (j : ℕ) : Continuous (b.batch A j) :=
  continuous_poly _ _ _

theorem layer_continuous (A : ι → ℂ) (q : ℕ) (γ : ℝ) : Continuous (b.layer A q γ) :=
  continuous_finset_sum _ (fun j _ => continuous_const.mul (b.batch_continuous A j))

theorem layer_mean (A : ι → ℂ) (q : ℕ) (γ : ℝ) :
    (∫ u, b.layer A q γ u ∂omega) = 0 := by
  unfold layer
  rw [integral_finset_sum _ (fun j _ =>
    ((b.batch_continuous A j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul (γ:ℂ))]
  apply Finset.sum_eq_zero
  intro j _
  erw [integral_const_mul (γ:ℂ) (b.batch A j),batch,poly_mean (b.depth_pos j),mul_zero]

theorem layer_increment {J : ℝ} (hJ : 0 < J) (m : Sites 5)
    (A : ι → ℂ) (q : ℕ) (γ : ℝ) :
    increment J m (b.layer A q γ) =
      ∑ j ∈ Finset.range q, (γ:ℂ) * increment J m (b.batch A j) := by
  unfold layer
  rw [increment_sum hJ m _ (F:=fun j u => (γ:ℂ) * b.batch A j u)
    (fun j => continuous_const.mul (b.batch_continuous A j))]
  exact Finset.sum_congr rfl fun _ _ => increment_const_mul _ _ _ _

theorem layer_small {J : ℝ} (hJ : 0 < J) (m : Sites 5)
    (A : ι → ℂ) (q : ℕ) (γ : ℝ) (hm : |(m.val:ℝ)| < M/10) :
    increment J m (b.layer A q γ) = 0 := by
  rw [b.layer_increment hJ]
  exact Finset.sum_eq_zero fun j _ => by
    rw [batch, at_miss hJ (b.depth_pos j) _ m (fun p => b.isolated p m hm),mul_zero]

variable {X : Type*} [TopologicalSpace X] {A : X → ι → ℂ}

omit [Fintype ι] in
lemma coeff_continuous (hc : ∀ i, Continuous (fun x => A x i))
    {j : ℕ} (w : Word ι j) : Continuous (fun x => coeff (A x) w) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    simp_rw [coeff]
    apply Continuous.mul _ (ih _)
    cases w 0 with
    | none => exact continuous_const
    | some i => exact (hc i).neg

theorem layer_continuous_coeff {J : ℝ} (hJ : 0 < J) (m : Sites 5) (q : ℕ) (γ : ℝ)
    (hc : ∀ i, Continuous (fun x => A x i)) :
    Continuous (fun x => increment J m (b.layer (A x) q γ)) := by
  simp_rw [b.layer_increment hJ]
  refine continuous_finset_sum _ fun j _ => continuous_const.mul ?_
  exact poly_continuous_coeff _ (b.unit (n:=j))
    (c:=fun x p => -A x p.1 * coeff (A x) p.2)
    (fun p => (hc _).neg.mul (coeff_continuous hc _)) hJ (b.depth_pos j) m

#print axioms lower
#print axioms layer_mean
#print axioms layer_small
#print axioms layer_continuous_coeff
end RieszDigits.Blocks
