import PlainStatement

/-!
# The moment cutoff and finite selections of an iid process

Every finite choice of distinct coordinates of one iid process gives the same
reading at a given size. Absolute powers are integrable exactly
through order 4j+4. Positive rescaling preserves asymmetry about every
point.
-/
open MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal NNReal
open AbsoluteMoment AbsoluteMoment.Atomic
noncomputable section
namespace AbsoluteMoment.Atomic.Walk

variable {j : ℕ} {σ : ℝ} {μ : ProbabilityMeasure ℝ}

theorem exact_cutoff (h : PaperLaw j σ μ) (k : ℕ) :
    Integrable (fun x : ℝ => |x|^k) (μ : Measure ℝ) ↔ k ≤ 4*j+4 := by
  constructor
  · intro hk
    by_contra! hh
    apply h.not_integrable_cutoff
    refine ((integrable_const (μ := (μ : Measure ℝ)) (1:ℝ)).add hk).mono'
      (by fun_prop) (Filter.Eventually.of_forall ?_)
    intro x
    simp only [Real.norm_eq_abs,abs_pow,abs_abs,Pi.add_apply]
    rcases le_total |x| 1 with hx|hx
    · exact le_trans (pow_le_one₀ (abs_nonneg x) hx)
        (le_add_of_nonneg_right (by positivity))
    · exact le_trans (pow_le_pow_right₀ hx (by omega : 4*j+5 ≤ k))
        (le_add_of_nonneg_left zero_le_one)
  · intro hk
    simpa only [abs_pow] using (h.moments k hk).1.abs

theorem finite_selection {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (μ : Measure ℝ) P)
    (n : ℕ) (f : Fin n → ℕ) (hf : Function.Injective f) :
    (∫ ω, |∑ i, X (f i) ω| ∂P) = Prefix.absSumMoment μ n := by
  have hi : iIndepFun (fun i : Fin n => X (f i)) P := hind.precomp hf
  have hm (i : Fin n) := (hlaw (f i)).aemeasurable
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map hm).mp hi
  simp_rw [fun i : ℕ => (hlaw i).map_eq] at hmap
  change _ = ∫ x : Fin n → ℝ, |∑ i, x i| ∂Measure.pi (fun _ => (μ : Measure ℝ))
  rw [← hmap,integral_map (aemeasurable_pi_lambda _ hm) (by fun_prop)]

theorem reflected_scale (h : PaperLaw j σ μ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (scale μ b : Measure ℝ).map (fun x => 2*c-x) ≠ (scale μ b : Measure ℝ) := by
  intro he
  apply h.asymmetric (c/b)
  have h' := congrArg (fun ν : Measure ℝ => ν.map (fun x => x / b)) he
  simp only [scale,ProbabilityMeasure.toMeasure_map] at h'
  rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at h'
  have hid : (fun x : ℝ => x / b) ∘ (fun x => b*x) = id := by
    funext x
    simp [hb.ne']
  have href : ((fun x : ℝ => x / b) ∘ (fun x => 2*c-x)) ∘ (fun x => b*x) =
      (fun x => 2*(c/b)-x) := by
    funext x
    simp only [Function.comp_apply]
    field_simp
  rw [hid,href,Measure.map_id] at h'
  exact h'

/-- One infinite product carries all the readings and all the moments.
Here the divergent absolute power excludes every Gaussian law. -/
theorem simultaneous :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∃ (σ : ℝ) (μ : Measure ℝ) (P : Measure (ℕ → ℝ)),
        1 < σ ∧ IsProbabilityMeasure μ ∧
        P = Measure.infinitePi (fun _ : ℕ => μ) ∧ IsProbabilityMeasure P ∧
        iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i) P ∧
        (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ => ω i) μ P) ∧
        (∀ n : ℕ, 0 < n →
          Integrable (fun ω => |∑ i ∈ Finset.range n, ω i|) P ∧
          (∫ ω, |∑ i ∈ Finset.range n, ω i| ∂P) = √(2*n/π)) ∧
        (∀ (m : ℝ) (v : ℝ≥0), μ ≠ gaussianReal m v) ∧
        μ {x | ∃ (r : ℕ) (m : ℤ), (5:ℝ)^r * (σ*x) = m} = 1 ∧
        (∀ x : ℝ, 0 < μ {x} ↔ ∃ (r : ℕ) (m : ℤ), (5:ℝ)^r * (σ*x) = m) ∧
        0 < μ {0} ∧ (∀ c : ℝ, μ.map (fun x => 2*c-x) ≠ μ) ∧
        (∀ k : ℕ, k ≤ 4*j+4 →
          Integrable (fun x : ℝ => x^k) μ ∧
          Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) ∧
          (∫ x : ℝ, x^k ∂μ) = ∫ x : ℝ, x^k ∂gaussianReal 0 1) ∧
        (∀ k : ℕ, Integrable (fun x : ℝ => |x|^k) μ ↔ k ≤ 4*j+4) ∧
        (¬ Integrable (fun x : ℝ => |x|^(4*j+5)) μ) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → (charFun μ t).im = 0) ∧
        (∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ < 1) ∧
        Filter.Tendsto (fun g : ℕ => charFun μ (2*π*σ*5^g))
          Filter.atTop (nhds 1) := by
  obtain ⟨j₀,hj⟩ := AbsoluteMoment.Atomic.theorem11.walks
  refine ⟨j₀,fun j hge => ?_⟩
  obtain ⟨σ,μ,P,hσ,hμ,hp,hp1,hi,hl,hs⟩ := hj j hge
  refine ⟨σ,μ,P,hσ,inferInstance,hp,hp1,hi,hl,hs,?_,hμ.concentrated,hμ.positive_iff hσ,
    hμ.atom_zero hσ,hμ.asymmetric,
    fun k hk => ⟨(hμ.moments k hk).1,AbsoluteMoment.Atomic.gaussian_power_integrable k,
      (hμ.moments k hk).2⟩,exact_cutoff hμ,hμ.not_integrable_cutoff,hμ.real_near_zero,
    fun _ => hμ.strict_charFun hσ,(hμ.returns hσ).limit⟩
  intro m v he
  apply hμ.not_integrable_cutoff
  rw [he]
  exact integrable_pow_abs_of_mem_interior_integrableExpSet (X := id)
    (by rw [integrableExpSet_id_gaussianReal,interior_univ]; trivial) _

/-- In the square-root normalization the same law is asymmetric and
different from every real Gaussian. It obeys all times on every iid
realization and has a positive atom at zero. -/
theorem original_units :
    ∃ μ : ProbabilityMeasure ℝ,
      0 < (μ : Measure ℝ) {0} ∧
      (∀ (m : ℝ) (v : ℝ≥0), (μ : Measure ℝ) ≠ gaussianReal m v) ∧
      (∀ c : ℝ, (μ : Measure ℝ).map (fun x => 2*c-x) ≠ (μ : Measure ℝ)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ}, iIndepFun X P → (∀ i, HasLaw (X i) (μ : Measure ℝ) P) →
        ∀ n : ℕ, 0 < n → ∀ f : Fin n → ℕ, Function.Injective f →
          Integrable (fun ω => |∑ i, X (f i) ω|) P ∧
          (∫ ω, |∑ i, X (f i) ω| ∂P) = √n := by
  obtain ⟨j₀,hj⟩ := theorem11
  obtain ⟨σ,hσ,μ,hμ⟩ := hj j₀ le_rfl
  have ho := hμ.original hσ
  refine ⟨_,ho.2.1,ho.2.2,reflected_scale hμ (by positivity),?_⟩
  intro Ω _ P _ X hi hl n hn f hf
  have he := (finite_selection hi hl n f hf).trans (ho.1 n hn)
  exact ⟨sum_integrable_of_positive (by positivity) he,he⟩

#print axioms simultaneous
#print axioms original_units
end AbsoluteMoment.Atomic.Walk
