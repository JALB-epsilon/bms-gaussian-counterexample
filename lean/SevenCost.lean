import SevenSymbols

/-!
# Sums of symbol estimates in one residue class

A common majorant is used separately at each grid point. The anchor
and its remaining representatives can be bounded before using the
lattice estimate. Multiplication by a uniformly controlled factor
is allowed to depend on the representative.
-/

namespace SectionSeven

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open SectionNine
open SectionFive (Scale)
open SectionSix (Tree)
open AtomicMellin (Units₅)
open ContinuousMellin (Site twist)
open scoped AtomicMellin

namespace Cost
variable {ι : Type*} {k : ℕ} {D E : ℝ} {p q : ι → Prop} {F G : ι → Profile}

theorem nonneg (h : Cost k D p F) : 0 ≤ D := by
  obtain ⟨_,hd,_,he,_⟩ := h
  exact (tsum_nonneg hd).trans he

theorem mono (h : Cost k D p F) (he : D ≤ E) : Cost k E p F := by
  obtain ⟨d,hp,hs,hh,hb⟩ := h
  exact ⟨d,hp,hs,hh.trans he,hb⟩

theorem restrict (h : Cost k D p F) (hq : ∀ i, q i → p i) : Cost k D q F := by
  obtain ⟨d,hp,hs,hh,hb⟩ := h
  exact ⟨d,hp,hs,hh,fun i hi => hb i (hq i hi)⟩

theorem congr (h : Cost k D p F) (he : ∀ i, p i → F i = G i) : Cost k D p G := by
  obtain ⟨d,hp,hs,hh,hb⟩ := h
  exact ⟨d,hp,hs,hh,fun i hi => he i hi ▸ hb i hi⟩

theorem mul (h : Cost k D p F) (he : 0 ≤ E) (hg : ∀ i, p i → Symbol k E (G i)) :
    Cost k (16*D*E) p (fun i => F i * G i) := by
  obtain ⟨d,hp,hs,hh,hb⟩ := h
  refine ⟨_,fun i => mul_nonneg (mul_nonneg (by norm_num) (hp i)) he,
    (hs.mul_left 16).mul_right E,?_,fun i hi => (hb i hi).mul (hg i hi)⟩
  rw [tsum_mul_right,tsum_mul_left]
  gcongr

theorem mul_const (h : Cost k D p F) (c : ι → ℂ)
    (he : 0 ≤ E) (hg : ∀ i, p i → ‖c i‖ ≤ E) :
    Cost k (D*E) p (fun i ξ => F i ξ * c i) := by
  obtain ⟨d,hp,hs,hh,hb⟩ := h
  refine ⟨_,fun i => mul_nonneg (hp i) he,hs.mul_right E,?_,fun i hi => ?_⟩
  · rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hh he
  · exact ((hb i hi).mul_const _).mono (mul_le_mul_of_nonneg_left (hg i hi) (hp i))

theorem anchor (i : ι) (hi : Symbol k E (F i))
    (h : Cost k D (fun m => p m ∧ m ≠ i) F) :
    Cost k (E+D) p F := by
  classical
  obtain ⟨d,hp,hs,hh,hb⟩ := h
  let e : ι → ℝ := fun j => if j = i then E else 0
  have he : HasSum e E := hasSum_ite_eq i E
  have hn (j : ι) : 0 ≤ e j := by
    unfold e
    split
    · exact hi.nonneg
    · exact le_rfl
  refine ⟨_,fun j => add_nonneg (hn j) (hp j),he.summable.add hs,?_,fun j hj => ?_⟩
  · rw [he.summable.tsum_add hs,he.tsum_eq]
    exact add_le_add le_rfl hh
  · by_cases heq : j = i
    · subst j
      exact hi.mono (by simpa [e] using hp i)
    · exact (hb j ⟨hj,heq⟩).mono (le_add_of_nonneg_left (hn j))

/-- Sum the inverse transforms of the representatives at one lattice point.
The bound retains all four powers of spatial decay. -/
theorem kernel {ψ : Family} {C : ℝ} (h : Cost k D p F) (hp : Bands ψ C) (x : ℝ) :
    ‖∑' i : ι, {i | p i}.indicator (fun i => probe ψ (F i) k x) i‖ ≤
      1024*C*D*dyad k/(1+dyad k*|x|)^4 := by
  obtain ⟨d,hd,hs,hh,hb⟩ := h
  have hk := dyad_pos k
  have hc := hp.nonneg
  have h0 : 0 ≤ 1024*C*dyad k/(1+dyad k*|x|)^4 := by positivity
  apply (tsum_of_norm_bounded (hs.hasSum.mul_right _) _).trans
    ((mul_le_mul_of_nonneg_right hh h0).trans (le_of_eq (by ring)))
  intro i
  by_cases hi : p i
  · rw [indicator_of_mem (show i ∈ {i | p i} from hi)]
    exact (hp.kernel (hd i) (hb i hi) x).trans (le_of_eq (by ring))
  · rw [indicator_of_notMem (show i ∉ {i | p i} from hi),norm_zero]
    exact mul_nonneg (hd _) h0

end Cost


variable {t : Tree} {η : Measure Units₅} {J U N C : ℝ}
  {W v : ℕ → ℝ} {E : ℕ → ℕ → ℝ}

theorem SiteBounds.full (h : SiteBounds t η J U N W v E C)
    (hp : Dominant t.n N W v E C) (hn : 1 ≤ N) (k : ℕ) (i : Node t.n) :
    Cost k (2*C*N^5*E k i.1) (fun m => owner t m = some i)
      (T η J U (envelope W v) (sampling t v) i) := by
  have h0 : 0 < N := zero_lt_one.trans_le hn
  have hc := hp.positive
  have he := hp.nonneg k i.1
  have hh : C/N^14 ≤ C*N^5 :=
    (div_le_self hc (one_le_pow₀ hn)).trans (le_mul_of_one_le_right hc (one_le_pow₀ hn))
  apply ((Cost.anchor (p:=t.Last i.1 i.2) _ (h.site k i) (h.others k i)).restrict
    (fun m hm => (owner_some t i m).1 hm)).mono
  linarith only [mul_le_mul_of_nonneg_right hh he]

/-- Subtract the principal approximation only at the anchor. -/
def adjusted (t : Tree) (η : Measure Units₅) (J U : ℝ)
    (W v : ℕ → ℝ) (i : Node t.n) (m : Site) :=
  if m = t.grid.anchor i then
    T η J U (envelope W v) (sampling t v) i m - main W v (sampling t v) i
  else T η J U (envelope W v) (sampling t v) i m

theorem SiteBounds.error (h : SiteBounds t η J U N W v E C) (k : ℕ) (i : Node t.n) :
    Cost k (2*C/N^14*E k i.1) (fun m => owner t m = some i)
      (adjusted t η J U W v i) := by
  have he : Symbol k (C / N^14 * E k i.1)
      (adjusted t η J U W v i (t.grid.anchor i)) := by
    simpa only [adjusted,if_pos rfl] using h.difference k i
  have ho : Cost k (C/N^14 * E k i.1) (other t i) (adjusted t η J U W v i) :=
    (h.others k i).congr (fun m hm => by rw [adjusted,if_neg hm.2])
  apply ((Cost.anchor (p:=t.Last i.1 i.2) _ he ho).restrict
    (fun m hm => (owner_some t i m).1 hm)).mono
  exact le_of_eq (by ring)

#print axioms Cost.kernel
#print axioms SiteBounds.full
#print axioms SiteBounds.error
end
end SectionSeven
