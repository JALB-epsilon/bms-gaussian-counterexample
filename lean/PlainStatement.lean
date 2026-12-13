import Counterexample
import WalkStatement
import PaperFrequencies

/-!
# The counterexample in standard probability notation

The last four statements use only Lean and mathlib definitions. The
finite products use Measure.pi. Corollary 1 gives the iid process in the
original units. Corollary 2 compares the strict pointwise bound with
the limsup at infinity for a single law.
-/

noncomputable section
namespace AbsoluteMoment.Atomic
open MeasureTheory ProbabilityTheory Filter
open scoped Real ENNReal NNReal Topology

theorem PaperLaw.not_gaussian {j : ℕ} {σ : ℝ} {μ : ProbabilityMeasure ℝ}
    (h : PaperLaw j σ μ) (hσ : 1 < σ) (m : ℝ) (v : ℝ≥0) :
    (μ : Measure ℝ) ≠ gaussianReal m v := by
  intro he
  by_cases hv : v = 0
  · have h1 := h.first_two
    rw [he,hv,gaussianReal_zero_var,integral_dirac,integral_dirac] at h1
    obtain ⟨hm,hv'⟩ := h1
    simp [hm] at hv'
  · have hz : gaussianReal m v {0} = 0 :=
      gaussianReal_absolutelyContinuous m hv (measure_singleton (0:ℝ))
    exact (h.atom_zero hσ).ne' (by rw [he,hz])

/-- Theorem 1 in probability notation, with the atom at zero, density of the
atoms, strict modulus bound and returns at 2πσ5ᵍ. For each sufficiently
large j, the same law and scale work for all n and all required k. -/
theorem gaussian_displacement_counterexample :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∃ (σ : ℝ) (μ : Measure ℝ),
      1 < σ ∧ IsProbabilityMeasure μ ∧
      μ {x | ∃ (r : ℕ) (m : ℤ), (5:ℝ)^r * (σ*x) = m} = 1 ∧
      (∀ x : ℝ, 0 < μ {x} ↔ ∃ (r : ℕ) (m : ℤ), (5:ℝ)^r * (σ*x) = m) ∧
      0 < μ {0} ∧ Dense {x : ℝ | 0 < μ {x}} ∧
      (∀ c : ℝ, μ.map (fun x : ℝ => 2*c-x) ≠ μ) ∧
      (∀ (m : ℝ) (v : ℝ≥0), μ ≠ gaussianReal m v) ∧
      (∫ x : ℝ, x ∂μ) = 0 ∧ (∫ x : ℝ, x^2 ∂μ) = 1 ∧
      (∀ n : ℕ, 0 < n →
        Integrable (fun x : Fin n → ℝ => |∑ i, x i|) (Measure.pi fun _ : Fin n => μ) ∧
        (∫ x : Fin n → ℝ, |∑ i, x i| ∂Measure.pi (fun _ : Fin n => μ)) = √(2*n/π)) ∧
      (∀ k : ℕ, k ≤ 4*j+4 →
        Integrable (fun x : ℝ => x^k) μ ∧
        Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) ∧
        (∫ x : ℝ, x^k ∂μ) = ∫ x : ℝ, x^k ∂gaussianReal 0 1) ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (|x|^(4*j+5)) ∂μ) = ⊤ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → (charFun μ t).im = 0) ∧
      (∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ < 1) ∧
      Tendsto (fun g : ℕ => 2*π*σ*5^g) atTop atTop ∧
      Tendsto (fun g : ℕ => charFun μ (2*π*σ*5^g)) atTop (𝓝 1) := by
  obtain ⟨j₀,hj⟩ := theorem1
  refine ⟨j₀,fun j hj₀ => ?_⟩
  obtain ⟨σ,hσ,μ,h⟩ := hj j hj₀
  refine ⟨σ,μ,hσ,inferInstance,h.concentrated,h.positive_iff hσ,
    h.atom_zero hσ,h.dense_atoms hσ,h.asymmetric,h.not_gaussian hσ,
    h.first_two.1,h.first_two.2,?_,?_,h.cutoff,h.real_near_zero,
    fun _ => h.strict_charFun hσ,(h.returns hσ).diverges,(h.returns hσ).limit⟩
  · intro n hn
    exact ⟨sum_integrable_of_positive (by positivity) (h.readings n hn),h.readings n hn⟩
  · intro k hk
    exact ⟨(h.moments k hk).1,gaussian_power_integrable k,(h.moments k hk).2⟩

/-- A finite moment budget may be set before the law is chosen. -/
theorem any_finite_moments (d : ℕ) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ 0 < μ {0} ∧
      (∀ c : ℝ, μ.map (fun x : ℝ => 2*c-x) ≠ μ) ∧
      (∀ (m : ℝ) (v : ℝ≥0), μ ≠ gaussianReal m v) ∧
      (∀ k : ℕ, k ≤ d → Integrable (fun x : ℝ => x^k) μ ∧
        (∫ x : ℝ, x^k ∂μ) = ∫ x : ℝ, x^k ∂gaussianReal 0 1) ∧
      ∀ n : ℕ, 0 < n →
        Integrable (fun x : Fin n → ℝ => |∑ i, x i|) (Measure.pi fun _ : Fin n => μ) ∧
        (∫ x : Fin n → ℝ, |∑ i, x i| ∂Measure.pi (fun _ : Fin n => μ)) = √(2*n/π) := by
  obtain ⟨_,_,μ,hσ,h,h0,hm⟩ := theorem1.finite_moments d
  refine ⟨μ,inferInstance,h0,h.asymmetric,h.not_gaussian hσ,hm,?_⟩
  intro n hn
  exact ⟨sum_integrable_of_positive (by positivity) (h.readings n hn),h.readings n hn⟩

/-- Corollary 1. One iid process in the original normalization E|Sₙ| = √n. -/
theorem corollary1 :
    ∃ (μ : Measure ℝ) (P : Measure (ℕ → ℝ)),
      IsProbabilityMeasure μ ∧ 0 < μ {0} ∧
      (∀ (m : ℝ) (v : ℝ≥0), μ ≠ gaussianReal m v) ∧
      IsProbabilityMeasure P ∧
      iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i) P ∧
      (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ => ω i) μ P) ∧
      ∀ n : ℕ, 0 < n →
        Integrable (fun ω => |∑ i ∈ Finset.range n, ω i|) P ∧
        (∫ ω, |∑ i ∈ Finset.range n, ω i| ∂P) = √n :=
  theorem1.original_walk

/-- Corollary 2. Strict modulus away from zero can coexist with the Gaussian
absolute moments and limsup one, even with a real characteristic function near zero. -/
theorem corollary2 :
    ∃ (σ : ℝ) (μ : Measure ℝ), 1 < σ ∧ IsProbabilityMeasure μ ∧
      0 < μ {0} ∧ (∀ c : ℝ, μ.map (fun x : ℝ => 2*c-x) ≠ μ) ∧
      (∀ (m : ℝ) (v : ℝ≥0), μ ≠ gaussianReal m v) ∧
      (∀ n : ℕ, 0 < n →
        Integrable (fun x : Fin n → ℝ => |∑ i, x i|) (Measure.pi fun _ : Fin n => μ) ∧
        (∫ x : Fin n → ℝ, |∑ i, x i| ∂Measure.pi (fun _ : Fin n => μ)) = √(2*n/π)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → (charFun μ t).im = 0) ∧
      (∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ < 1) ∧
      Tendsto (fun g : ℕ => charFun μ (2*π*σ*(5:ℝ)^g)) atTop (𝓝 1) ∧
      limsup (fun t : ℝ => ‖charFun μ t‖) (comap (fun t : ℝ => |t|) atTop) = 1 := by
  obtain ⟨j₀,hj⟩ := theorem1
  obtain ⟨σ,hσ,μ,h⟩ := hj j₀ le_rfl
  refine ⟨σ,μ,hσ,inferInstance,h.atom_zero hσ,h.asymmetric,h.not_gaussian hσ,?_,
    h.real_near_zero,fun _ => h.strict_charFun hσ,(h.returns hσ).limit,h.limsup_charFun hσ⟩
  intro n hn
  exact ⟨sum_integrable_of_positive (by positivity) (h.readings n hn),h.readings n hn⟩

#print axioms gaussian_displacement_counterexample
#print axioms any_finite_moments
#print axioms corollary1
#print axioms corollary2
end AbsoluteMoment.Atomic
