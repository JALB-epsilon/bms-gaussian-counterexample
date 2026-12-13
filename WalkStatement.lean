import Theorem11
import Mathlib.Probability.Independence.InfinitePi

/-!
# A single infinite walk in both normalizations

The theorem in the paper uses a fixed increment law and all its finite
products. Here the coordinates of one infinite product realize every
partial sum at once. The conclusions use mathlib's measures, independence
and integrability predicates directly.
-/

open MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal
noncomputable section
namespace AbsoluteMoment.Atomic

/-- On any probability space, the first n independent increments with
common law μ have the same sum reading as the n-fold product. -/
theorem iid_prefix_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (n : ℕ) :
    (∫ ω, |∑ i ∈ Finset.range n, X i ω| ∂P) =
      ∫ x : Fin n → ℝ, |∑ i, x i| ∂Measure.pi (fun _ : Fin n => μ) := by
  have hi : iIndepFun (fun i : Fin n => X i.val) P :=
    hind.precomp Fin.val_injective
  have hm (i : Fin n) := (hlaw i.val).aemeasurable
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map hm).mp hi
  simp_rw [fun i : ℕ => (hlaw i).map_eq] at hmap
  rw [← hmap, integral_map (aemeasurable_pi_lambda _ hm) (by fun_prop)]
  simp_rw [Finset.sum_range]

/-- On the canonical infinite product the coordinate process is iid. -/
theorem iid_coordinates (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i)
      (Measure.infinitePi (fun _ : ℕ => μ)) ∧
    (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ => ω i) μ
      (Measure.infinitePi (fun _ : ℕ => μ))) := by
  exact ⟨iIndepFun_infinitePi (P := fun _ : ℕ => μ)
    (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id),
    fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).hasLaw⟩

/-- A positive target rules out the value assigned to a nonintegrable
Bochner integral. The check applies independently at each n. -/
theorem sum_integrable_of_positive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {c : ℝ} (hc : 0 < c) (h : (∫ ω, f ω ∂P) = c) :
    Integrable f P := by
  by_contra he
  exact hc.ne ((integral_undef he).symm.trans h)

/-- The Gaussian comparison moments are genuine finite numbers. -/
theorem gaussian_power_integrable (k : ℕ) :
    Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id)
    (by rw [integrableExpSet_id_gaussianReal, interior_univ]; trivial) k

/-- The first two Gaussian moments give mean zero and second moment one. -/
theorem PaperLaw.first_two {j : ℕ} {σ : ℝ} {μ : ProbabilityMeasure ℝ}
    (h : PaperLaw j σ μ) :
    (∫ x : ℝ, x ∂(μ : Measure ℝ)) = 0 ∧
    (∫ x : ℝ, x^2 ∂(μ : Measure ℝ)) = 1 := by
  constructor
  · simpa [integral_id_gaussianReal] using (h.moments 1 (by omega)).2
  · rw [(h.moments 2 (by omega)).2]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at hv
    simpa [integral_id_gaussianReal] using hv

/-- The stated infinite absolute moment also fails ordinary integrability. -/
theorem PaperLaw.not_integrable_cutoff {j : ℕ} {σ : ℝ} {μ : ProbabilityMeasure ℝ}
    (h : PaperLaw j σ μ) :
    ¬Integrable (fun x : ℝ => |x|^(4*j+5)) (μ : Measure ℝ) := by
  intro he
  have hh : 0 ≤ᵐ[(μ : Measure ℝ)] (fun x : ℝ => |x|^(4*j+5)) :=
    Filter.Eventually.of_forall (fun _ => by dsimp; positivity)
  exact ((lintegral_ofReal_ne_top_iff_integrable he.aestronglyMeasurable hh).mpr he) h.cutoff

/-- Every realized iid sequence with this law has the prescribed readings.
The times are quantified after the process and the law. -/
theorem PaperLaw.walk_on {j : ℕ} {σ : ℝ} {μ : ProbabilityMeasure ℝ}
    (h : PaperLaw j σ μ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ : Measure ℝ) P)
    (n : ℕ) (hn : 0 < n) :
    Integrable (fun ω => |∑ i ∈ Finset.range n, X i ω|) P ∧
    (∫ ω, |∑ i ∈ Finset.range n, X i ω| ∂P) = √(2 * n / π) := by
  have he := (iid_prefix_integral hind hlaw n).trans (h.readings n hn)
  exact ⟨sum_integrable_of_positive (by positivity) he, he⟩

/-- For every sufficiently large j there is a single infinite iid walk.
The same probability measure on paths realizes all prefix lengths. -/
theorem Theorem11.walks (h : Theorem11) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∃ (σ : ℝ) (μ : ProbabilityMeasure ℝ) (P : Measure (ℕ → ℝ)),
        1 < σ ∧ PaperLaw j σ μ ∧
        P = Measure.infinitePi (fun _ : ℕ => (μ : Measure ℝ)) ∧
        IsProbabilityMeasure P ∧
        iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i) P ∧
        (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ => ω i) (μ : Measure ℝ) P) ∧
        ∀ n : ℕ, 0 < n →
          Integrable (fun ω => |∑ i ∈ Finset.range n, ω i|) P ∧
          (∫ ω, |∑ i ∈ Finset.range n, ω i| ∂P) = √(2 * n / π) := by
  obtain ⟨j₀,hj⟩ := h
  refine ⟨j₀, ?_⟩
  intro j hge
  obtain ⟨σ,hσ,μ,hμ⟩ := hj j hge
  obtain ⟨hi,hl⟩ := iid_coordinates (μ : Measure ℝ)
  exact ⟨σ,μ,_,hσ,hμ,rfl,inferInstance,hi,hl,hμ.walk_on hi hl⟩

/-- The original units. One probability law, distinct from every real
Gaussian, yields an actual iid sequence with mean absolute sums √n. -/
theorem Theorem11.original_walk (h : Theorem11) :
    ∃ (μ : Measure ℝ) (P : Measure (ℕ → ℝ)),
      IsProbabilityMeasure μ ∧ 0 < μ {0} ∧
      (∀ (m : ℝ) (v : ℝ≥0), μ ≠ gaussianReal m v) ∧
      IsProbabilityMeasure P ∧
      iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i) P ∧
      (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ => ω i) μ P) ∧
      ∀ n : ℕ, 0 < n →
        Integrable (fun ω => |∑ i ∈ Finset.range n, ω i|) P ∧
        (∫ ω, |∑ i ∈ Finset.range n, ω i| ∂P) = √n := by
  obtain ⟨j₀,hj⟩ := h
  obtain ⟨σ,hσ,ν,hν⟩ := hj j₀ le_rfl
  let μ := scale ν (√(π / 2))
  have he : Counterexample μ := hν.original hσ
  obtain ⟨hi,hl⟩ := iid_coordinates (μ : Measure ℝ)
  refine ⟨μ, Measure.infinitePi (fun _ : ℕ => (μ : Measure ℝ)), inferInstance,
    he.2.1, he.2.2, inferInstance, hi, hl, ?_⟩
  intro n hn
  have ht := (iid_prefix_integral hi hl n).trans (he.1 n hn)
  exact ⟨sum_integrable_of_positive (by positivity) ht, ht⟩

#print axioms Theorem11.walks
#print axioms Theorem11.original_walk

end AbsoluteMoment.Atomic
