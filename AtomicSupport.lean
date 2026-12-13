import AtomicAssembly

/-!
# Atomic laws in the two normalizations

We keep the measure constructed from one family of Fourier rows. Its positive
atoms are exactly the rescaled locations, and the main characteristic-function
values survive the side correction. For the canonical representatives of
ℤ[1/5] modulo one this gives high-frequency returns for the same law.
The interval estimates and the construction of the rows remain hypotheses.
-/

namespace AbsoluteMoment.Atomic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real
noncomputable section

/-- An integrable increment with square-root readings has mean zero.
Testing the readings at square times suffices. -/
theorem centered_of_sqrt {P : ProbabilityMeasure ℝ} (hi : Integrable id (P : Measure ℝ))
    {c : ℝ} (h : ∀ n : ℕ, 0 < n → Prefix.absSumMoment P n = c * √n) :
    (∫ x, x ∂(P : Measure ℝ)) = 0 := by
  let m := ∫ x, x ∂(P : Measure ℝ)
  have hbound (n : ℕ) (hn : 0 < n) : (n : ℝ) * |m| ≤ c * √n := by
    have hcoord (i : Fin n) :
        Integrable (fun x : Fin n → ℝ => x i) (Prefix.iidProduct P n) :=
      (measurePreserving_eval (fun _ : Fin n => (P : Measure ℝ)) i).integrable_comp_of_integrable hi
    have heval (i : Fin n) :
        (∫ x : Fin n → ℝ, x i ∂(Prefix.iidProduct P n)) = m := by
      have hp := measurePreserving_eval (fun _ : Fin n => (P : Measure ℝ)) i
      unfold m
      rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (by fun_prop)]
      rfl
    rw [← h n hn, Prefix.absSumMoment]
    have he : (∫ x : Fin n → ℝ, ∑ i, x i ∂(Prefix.iidProduct P n)) = (n : ℝ) * m := by
      rw [integral_finset_sum _ (fun i _ => hcoord i)]
      simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, ← he]
    exact abs_integral_le_integral_abs
  change m = 0
  by_contra hm
  have hpos := abs_pos.mpr hm
  obtain ⟨k,hk⟩ := exists_nat_gt (max (0:ℝ) (c / |m|))
  obtain ⟨hk0,hkc⟩ := max_lt_iff.mp hk
  have hb := hbound (k^2) (pow_pos (by exact_mod_cast hk0) _)
  rw [Nat.cast_pow, Real.sqrt_sq hk0.le, sq, mul_assoc, mul_comm c] at hb
  exact ((div_lt_iff₀ hpos).mp hkc).not_ge ((mul_le_mul_iff_right₀ hk0).mp hb)

/-- The points with positive singleton mass exhaust the law. The parameter
`s` is the reciprocal spatial scale, so the atom set is {x | s*x ∈ S}. -/
structure AtomicLaw (P : ProbabilityMeasure ℝ) (S : Set ℝ) (s : ℝ) (f : ℝ → ℂ) : Prop where
  countable : {x : ℝ | s * x ∈ S}.Countable
  concentrated : ∀ᵐ x ∂(P : Measure ℝ), s * x ∈ S
  positive : ∀ x : ℝ, s * x ∈ S → 0 < (P : Measure ℝ) {x}
  integrable : Integrable id (P : Measure ℝ)
  centered : (∫ x, x ∂(P : Measure ℝ)) = 0
  main : ∀ t : ℝ, f t ≠ 0 → charFun (P : Measure ℝ) (s * t) = f t

variable {P : ProbabilityMeasure ℝ} {S : Set ℝ} {s : ℝ} {f : ℝ → ℂ}

theorem AtomicLaw.mass_iff (h : AtomicLaw P S s f) (x : ℝ) :
    0 < (P : Measure ℝ) {x} ↔ s * x ∈ S := by
  refine ⟨fun hp => ?_, h.positive x⟩
  by_contra hx
  exact hp.not_ge ((measure_mono (singleton_subset_iff.mpr hx)).trans_eq
    (ae_iff.mp h.concentrated))

/-- No reflection about any real center preserves the law. -/
def Asymmetric (P : ProbabilityMeasure ℝ) : Prop :=
  ∀ m : ℝ, (P : Measure ℝ).map (fun x => 2 * m - x) ≠ (P : Measure ℝ)

/-- A nonreal main value is enough. Centering first forces the center
of a hypothetical reflection to be zero. -/
theorem AtomicLaw.asymmetric (h : AtomicLaw P S s f) (hf : ∃ t, (f t).im ≠ 0) :
    Asymmetric P := by
  rintro m hm
  have hmean := congrArg (fun ν : Measure ℝ => ∫ x, x ∂ν) hm
  dsimp only at hmean
  have hi : Integrable (fun x => x) (P : Measure ℝ) := h.integrable
  rw [integral_map (by fun_prop) (by fun_prop), integral_sub (integrable_const _) hi,
    integral_const, probReal_univ, one_smul, h.centered] at hmean
  have hm0 : m = 0 := by linarith
  have hneg : (P : Measure ℝ).map (fun x => (-1:ℝ) * x) = (P : Measure ℝ) := by
    simpa [hm0] using hm
  obtain ⟨t,ht⟩ := hf
  have ht0 : f t ≠ 0 := fun hz => ht (by rw [hz, Complex.zero_im])
  have he := congrArg (fun ν : Measure ℝ => charFun ν (s * t)) hneg
  dsimp only at he
  rw [charFun_map_mul, neg_one_mul, charFun_neg, h.main t ht0] at he
  have him := congrArg Complex.im he
  rw [Complex.conj_im] at him
  exact ht (by linarith)

section Assembly

variable {ι : Type*}

private theorem integrable_scale {μ : ProbabilityMeasure ℝ} (hi : Integrable id (μ : Measure ℝ))
    (b : ℝ) : Integrable id (scale μ b : Measure ℝ) := by
  rw [scale, ProbabilityMeasure.toMeasure_map, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact hi.const_mul b

/-- Scale the actual mass expansion. Countability follows from positivity
and summability of the coefficients, without a countability hypothesis. -/
private theorem atomicLaw_of_expansion
    (x p : ι → ℝ) (hp : ∀ i, 0 < p i) (hs : Summable p)
    (μ : ProbabilityMeasure ℝ) (hμ : (μ : Measure ℝ) = massMeasure x p)
    (hi : Integrable id (μ : Measure ℝ)) {g : ℝ → ℂ}
    (hsep : Separated f g) (hcf : charFun (μ : Measure ℝ) = glue f g)
    {b c : ℝ} (hbs : b * s = 1)
    (hobs : ∀ n : ℕ, 0 < n → Prefix.absSumMoment (scale μ b) n = c * √n) :
    AtomicLaw (scale μ b) (range x) s f := by
  haveI : Countable ι := countable_univ_iff.mp <|
    hs.countable_support.mono (fun i _ => (hp i).ne')
  have hsb : s * b = 1 := (mul_comm _ _).trans hbs
  have hcount : {y : ℝ | s * y ∈ range x}.Countable := by
    apply (countable_range (fun i => b * x i)).mono
    rintro y ⟨i,hi⟩
    exact ⟨i, by dsimp only; rw [hi, ← mul_assoc, hbs, one_mul]⟩
  have hint := integrable_scale hi b
  refine ⟨hcount, ?_, ?_, hint, centered_of_sqrt hint hobs, ?_⟩
  · rw [scale, ProbabilityMeasure.toMeasure_map, hμ, ae_map_iff (by fun_prop) hcount.measurableSet,
        massMeasure, Measure.ae_sum_iff]
    intro i
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq, eventually_pure, ← mul_assoc, hsb, one_mul]
    exact mem_range_self i
  · rintro y ⟨i,hi⟩
    rw [scale, ProbabilityMeasure.toMeasure_map, hμ,
      Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    apply (mass_pos x p hp i).trans_le
    refine measure_mono (singleton_subset_iff.mpr ?_)
    change b * x i = y
    rw [hi, ← mul_assoc, hbs, one_mul]
  · intro t ht
    have hg := (hsep t).1.resolve_left ht
    have hneg := (hsep t).2.1.resolve_left ht
    rw [scale, ProbabilityMeasure.toMeasure_map, charFun_map_mul, ← mul_assoc, hbs,
      one_mul, hcf, glue, hg, hneg, map_zero, add_zero, add_zero]

/-- The paper uses X with readings √(2n/π). The handout uses P, the
image of X under multiplication by √(π/2), with readings √n. -/
structure LawPair (S : Set ℝ) (σ : ℝ) (f : ℝ → ℂ)
    (X P : ProbabilityMeasure ℝ) : Prop where
  rescale : P = scale X (√(π / 2))
  observations : ∀ n : ℕ, 0 < n → Prefix.absSumMoment X n = √(2 * n / π)
  counterexample : Counterexample P
  paper : AtomicLaw X S σ f
  handout : AtomicLaw P S (σ / √(π / 2)) f

private theorem scale_scale (μ : ProbabilityMeasure ℝ) (b c : ℝ) :
    scale (scale μ b) c = scale μ (c * b) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [scale, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, mul_assoc]

/-- A single set of rows for the residual determined by f suffices for
both normalizations, at all times and all locations simultaneously. -/
theorem lawPair_of_rows_mass (a : ι → ℝ) (ha : ∃ u, a u = 0) {σ : ℝ} (hσ : 0 < σ)
    (f : ℝ → ℂ) (hi : ∀ n : ℕ, 0 < n → Integrable (defect σ n f))
    (R : Rows a σ f (fun n => -σ * (∫ t, defect σ n f t) / 2)) :
    ∃ X P : ProbabilityMeasure ℝ, LawPair (range (loc a)) σ f X P ∧
      (X : Measure ℝ) = (massMeasure (loc a)
        (fun j => R.w j.1 * (R.B j + R.e j + R.d j))).map (fun x => σ⁻¹ * x) := by
  let p := fun j : ι × ℤ => R.w j.1 * (R.B j + R.e j + R.d j)
  have hp (j) : 0 < p j := positive_bracket (R.posB j) (R.posW j.1) (R.errors j)
  have henv : Summable (fun j => p j * (1 + |loc a j|)) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hp j).le (by positivity))
      ?_ (R.envelope.mul_left 2)
    intro j
    rw [← mul_assoc (2:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold p
    rw [mul_left_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (R.posW j.1).le
    linarith [R.errors j, le_abs_self (R.e j), le_abs_self (R.d j), R.posB j]
  have hs : Summable p := Summable.of_nonneg_of_le (fun j => (hp j).le)
    (fun j => le_mul_of_one_le_right (hp j).le (le_add_of_nonneg_right (abs_nonneg _))) henv
  have hsm : Summable (fun j => p j * |loc a j|) := by
    simpa [mul_add] using henv.sub hs
  have hexp := expansion_of_cosets a p hp hs R.F R.row _ R.coeff R.twist R.synthesis
  let μ : ProbabilityMeasure ℝ :=
    ⟨massMeasure (loc a) p, prob_of_expansion (loc a) p hp _ R.origin hexp⟩
  have hiμ : Integrable id (μ : Measure ℝ) := first_moment (loc a) p hp hsm
  have hcf : charFun (μ : Measure ℝ) = glue f R.g := mass_char (loc a) p hp _ R.origin hexp
  have hatom : 0 < (μ : Measure ℝ) {0} := by
    obtain ⟨u,hu⟩ := ha
    simpa [μ, loc, hu] using mass_pos (loc a) p hp (u,0)
  let X := scale μ σ⁻¹
  let P := scale μ (√(π / 2) / σ)
  have hk : 0 < √(π / 2) := by positivity
  have hP : Counterexample P := counterexample_of_cells μ hiμ hatom hσ f R.g R.sep hcf
    (fun n => -σ * (∫ t, defect σ n f t) / 2) (fun n hn => ⟨hi n hn, rfl⟩) R.correction
  have hlink : P = scale X (√(π / 2)) := by
    unfold X P
    rw [scale_scale, div_eq_mul_inv]
  have hX (n : ℕ) (hn : 0 < n) : Prefix.absSumMoment X n = √(2 * n / π) := by
    have hiX : Integrable id (X : Measure ℝ) := integrable_scale hiμ _
    have he := hP.1 n hn
    rw [hlink, scale_obs X hiX hk] at he
    apply mul_left_cancel₀ hk.ne'
    rw [he, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [Real.pi_ne_zero]
  refine ⟨X, P, ⟨hlink, hX, hP, ?_, ?_⟩, rfl⟩
  · apply atomicLaw_of_expansion (loc a) p hp hs μ rfl hiμ R.sep hcf
      (inv_mul_cancel₀ hσ.ne') (c := √(2 / π))
    intro n hn
    rw [hX n hn, ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  · apply atomicLaw_of_expansion (loc a) p hp hs μ rfl hiμ R.sep hcf
      (by field_simp) (c := 1)
    intro n hn
    rw [hP.1 n hn, one_mul]

theorem lawPair_of_rows (a : ι → ℝ) (ha : ∃ u, a u = 0) {σ : ℝ} (hσ : 0 < σ)
    (f : ℝ → ℂ) (hi : ∀ n : ℕ, 0 < n → Integrable (defect σ n f))
    (R : Rows a σ f (fun n => -σ * (∫ t, defect σ n f t) / 2)) :
    ∃ X P : ProbabilityMeasure ℝ, LawPair (range (loc a)) σ f X P := by
  obtain ⟨X, P, hh, _⟩ := lawPair_of_rows_mass a ha hσ f hi R
  exact ⟨X, P, hh⟩

/-- The same interval and row hypotheses as
`counterexample_of_interval_estimates`, retaining the two laws. -/
theorem lawPair_of_interval_estimates (a : ι → ℝ) (ha : ∃ u, a u = 0)
    {σ C W : ℝ} (hσ : 1 ≤ σ) (hC0 : 1 ≤ C) (hC : C ≤ σ) (hW : W ≤ σ)
    (f : ℝ → ℂ) (D Q U E : ℕ → ℝ)
    (hi : ∀ n : ℕ, 0 < n → Integrable (defect σ n f))
    (hsplit : ∀ n : ℕ, 0 < n → (∫ t, defect σ n f t) =
      σ * U n + (D n * Q n + E n) / (4 * Real.pi^2 * σ))
    (hcentral : ∀ n : ℕ, 0 < n →
        |U n + D n / (4 * Real.pi^2 * σ^2) * Q n| ≤ 1 / σ^(25*n))
    (hreturn : ∀ n : ℕ, 0 < n → |E n| ≤ 4 * Real.pi^2 * C * W / σ^(125*n))
    (hbuild : ∀ r : ℕ → ℝ, (∀ n : ℕ, 0 < n → |r n| ≤ 1 / σ^(9*n)) →
      Nonempty (Rows a σ f r)) :
    ∃ X P : ProbabilityMeasure ℝ, LawPair (range (loc a)) σ f X P := by
  have hσ0 : 0 < σ := by linarith
  have hr (n : ℕ) (hn : 0 < n) : |(-σ * ∫ t, defect σ n f t) / 2| ≤ 1 / σ^(9*n) :=
    residual_bound hn hσ (by linarith) hC hW <|
      join_estimates hσ0 hC0 (hsplit n hn) (hcentral n hn) (hreturn n hn)
  obtain ⟨R⟩ := hbuild (fun n => -σ * (∫ t, defect σ n f t) / 2) hr
  exact lawPair_of_rows a ha hσ0 f hi R

end Assembly

/-- All positive convolution powers retain precisely the same atoms
when the unscaled locations form an additive subgroup. -/
theorem AtomicLaw.iid_sum_atoms {G : AddSubgroup ℝ} (h : AtomicLaw P G s f)
    {n : ℕ} (hn : 0 < n) :
    let ν := (Prefix.iidProduct P n : Measure (Fin n → ℝ)).map (fun x => ∑ i, x i)
    (∀ᵐ y ∂ν, s * y ∈ G) ∧ (∀ y : ℝ, 0 < ν {y} ↔ s * y ∈ G) := by
  intro ν
  have hconc : ∀ᵐ y ∂ν, s * y ∈ G := by
    have hcoord (i : Fin n) : ∀ᵐ x ∂(Prefix.iidProduct P n : Measure (Fin n → ℝ)),
        s * x i ∈ G :=
      (measurePreserving_eval (fun _ : Fin n => (P : Measure ℝ)) i).quasiMeasurePreserving.ae
        h.concentrated
    unfold ν
    rw [ae_map_iff (p := fun y => s * y ∈ G) (by fun_prop) h.countable.measurableSet]
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    rw [Finset.mul_sum]
    exact G.sum_mem (fun i _ => hx i)
  refine ⟨hconc, fun y => ⟨fun hp => ?_, fun hy => ?_⟩⟩
  · by_contra hy
    exact hp.not_ge ((measure_mono (singleton_subset_iff.mpr hy)).trans_eq (ae_iff.mp hconc))
  · let j : Fin n := ⟨0,hn⟩
    let x := fun i : Fin n => if i = j then y else 0
    have hx : 0 < (Prefix.iidProduct P n : Measure (Fin n → ℝ)) {x} := by
      change 0 < Measure.pi (fun _ : Fin n => (P : Measure ℝ)) {x}
      rw [Measure.pi_singleton]
      apply pos_iff_ne_zero.mpr
      refine Finset.prod_ne_zero_iff.mpr (fun i _ => (h.positive _ ?_).ne')
      by_cases he : i = j
      · simpa [x, he] using hy
      · simp [x, he]
    unfold ν
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    exact hx.trans_le (measure_mono (singleton_subset_iff.mpr (by simp [x])))

section Five

/-- The additive group ℤ[1/5] in the real line. -/
def baseFive : AddSubgroup ℝ where
  carrier := {x | ∃ (d : ℕ) (k : ℤ), (5:ℝ)^d * x = k}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨d,k,hk⟩ ⟨e,l,hl⟩
    refine ⟨d+e, 5^e * k + 5^d * l, ?_⟩
    push_cast
    rw [← hk, ← hl, pow_add]
    ring
  neg_mem' := by
    rintro x ⟨d,k,hk⟩
    exact ⟨d, -k, by rw [mul_neg, hk, Int.cast_neg]⟩

theorem int_mem_baseFive (k : ℤ) : (k : ℝ) ∈ baseFive := ⟨0, k, by simp⟩

theorem countable_baseFive : (baseFive : Set ℝ).Countable := by
  apply (countable_range (fun j : ℕ × ℤ => (j.2 : ℝ) / 5^j.1)).mono
  rintro x ⟨d,k,hk⟩
  exact ⟨(d,k), by dsimp only; rw [← hk, mul_div_cancel_left₀ _ (by positivity)]⟩

/-- One representative in [0,1) for each residue modulo ℤ. -/
def FiveResidue := ↥((baseFive : Set ℝ) ∩ Ico 0 1)

instance : Countable FiveResidue := (countable_baseFive.mono inter_subset_left).to_subtype

def fiveRep (u : FiveResidue) : ℝ := u.val

theorem fiveRep_zero : ∃ u, fiveRep u = 0 :=
  ⟨⟨0, baseFive.zero_mem, le_rfl, zero_lt_one⟩, rfl⟩

/-- The integer part recovers the second index. -/
theorem loc_fiveRep_injective : Function.Injective (loc fiveRep) := by
  rintro ⟨u,k⟩ ⟨v,l⟩ h
  change u.val + (k : ℝ) = v.val + (l : ℝ) at h
  have hk := congrArg Int.floor h
  rw [Int.floor_add_intCast, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr u.property.2,
    Int.floor_eq_zero_iff.mpr v.property.2, zero_add, zero_add] at hk
  subst l
  have huv : u = v := Subtype.ext (add_right_cancel h)
  rw [huv]

/-- The fractional part gives a representative for every point. -/
theorem range_loc_fiveRep : range (loc fiveRep) = (baseFive : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨⟨u,k⟩,rfl⟩
    exact baseFive.add_mem u.property.1 (int_mem_baseFive k)
  · intro hx
    have hfract : Int.fract x ∈ baseFive := baseFive.sub_mem hx (int_mem_baseFive ⌊x⌋)
    let u : FiveResidue := ⟨Int.fract x, hfract, Int.fract_nonneg x, Int.fract_lt_one x⟩
    refine ⟨(u,⌊x⌋), ?_⟩
    change Int.fract x + (⌊x⌋ : ℝ) = x
    rw [add_comm, Int.floor_add_fract]

/-- Along frequencies growing to infinity, the characteristic function
converges to one. Every eventual bound strictly below one fails. -/
structure Returns (P : ProbabilityMeasure ℝ) (s : ℝ) : Prop where
  diverges : Tendsto (fun n : ℕ => 2 * π * s * 5^n) atTop atTop
  limit : Tendsto (fun n : ℕ => charFun (P : Measure ℝ) (2 * π * s * 5^n))
    atTop (𝓝 1)
  unbounded_frequencies : ∀ c : ℝ, c < 1 → ∀ T : ℝ,
    ∃ t : ℝ, T < t ∧ c < ‖charFun (P : Measure ℝ) t‖

theorem AtomicLaw.returns (h : AtomicLaw P baseFive s f) (hs : 0 < s) : Returns P s where
  diverges := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 5)).const_mul_atTop
    (by positivity)
  limit := group_returns P s h.concentrated
  unbounded_frequencies _ hc := no_cramer P hs h.concentrated hc

/-- The paper's representatives require no extra coverage or
countability hypotheses. A nonreal value of f is used only for
asymmetry. All the conclusions concern the same linked pair of laws. -/
theorem baseFive_of_interval_estimates
    {σ C W : ℝ} (hσ : 1 ≤ σ) (hC0 : 1 ≤ C) (hC : C ≤ σ) (hW : W ≤ σ)
    (f : ℝ → ℂ) (D Q U E : ℕ → ℝ)
    (hi : ∀ n : ℕ, 0 < n → Integrable (defect σ n f))
    (hsplit : ∀ n : ℕ, 0 < n → (∫ t, defect σ n f t) =
      σ * U n + (D n * Q n + E n) / (4 * Real.pi^2 * σ))
    (hcentral : ∀ n : ℕ, 0 < n →
        |U n + D n / (4 * Real.pi^2 * σ^2) * Q n| ≤ 1 / σ^(25*n))
    (hreturn : ∀ n : ℕ, 0 < n → |E n| ≤ 4 * Real.pi^2 * C * W / σ^(125*n))
    (hbuild : ∀ r : ℕ → ℝ, (∀ n : ℕ, 0 < n → |r n| ≤ 1 / σ^(9*n)) →
      Nonempty (Rows fiveRep σ f r)) :
    ∃ X P : ProbabilityMeasure ℝ, LawPair baseFive σ f X P ∧
      Returns X σ ∧ Returns P (σ / √(π / 2)) ∧
      ((∃ t : ℝ, (f t).im ≠ 0) → Asymmetric X ∧ Asymmetric P) := by
  have h := lawPair_of_interval_estimates fiveRep fiveRep_zero hσ hC0 hC hW f D Q U E
    hi hsplit hcentral hreturn hbuild
  rw [range_loc_fiveRep] at h
  obtain ⟨X,P,hpair⟩ := h
  have hσ0 : 0 < σ := by linarith
  exact ⟨X, P, hpair, hpair.paper.returns hσ0, hpair.handout.returns (by positivity),
    fun hf => ⟨hpair.paper.asymmetric hf, hpair.handout.asymmetric hf⟩⟩

end Five

#print axioms lawPair_of_rows
#print axioms lawPair_of_interval_estimates
#print axioms AtomicLaw.mass_iff
#print axioms AtomicLaw.asymmetric
#print axioms AtomicLaw.iid_sum_atoms
#print axioms countable_baseFive
#print axioms loc_fiveRep_injective
#print axioms baseFive_of_interval_estimates

end
end AbsoluteMoment.Atomic

