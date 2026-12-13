import RescaleRows

/-!
# Absolutely convergent trigonometric series with polynomial weights

The period is two. Expansions can repeat a frequency, so products use
Cartesian products of indexing sets and absolutely convergent series
use disjoint unions. This avoids any ordering of infinite convolutions.
-/

namespace AbsoluteMoment.Atomic.Side

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section

def weight (s n : ℕ) : ℝ := (1 + (n : ℝ)) ^ s

theorem one_le_weight (s n : ℕ) : 1 ≤ weight s n :=
  one_le_pow₀ (by simp)

theorem weight_pos (s n : ℕ) : 0 < weight s n :=
  lt_of_lt_of_le zero_lt_one (one_le_weight s n)

@[simp] theorem weight_zero (s : ℕ) : weight s 0 = 1 := by simp [weight]

theorem weight_mono {m n : ℕ} (s : ℕ) (h : m ≤ n) : weight s m ≤ weight s n := by
  unfold weight
  gcongr

theorem weight_add (s : ℕ) (k l : ℤ) :
    weight s (k+l).natAbs ≤ weight s k.natAbs * weight s l.natAbs := by
  apply (weight_mono s (Int.natAbs_add_le k l)).trans
  unfold weight
  rw [← mul_pow, Nat.cast_add]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [show 0 ≤ (k.natAbs:ℝ) * l.natAbs by positivity]

theorem weight_mul (s m n : ℕ) : weight s (m*n) ≤ weight s m * weight s n := by
  unfold weight
  rw [← mul_pow, Nat.cast_mul]
  apply pow_le_pow_left₀ (by positivity)
  linarith [show 0 ≤ (m:ℝ) by positivity, show 0 ≤ (n:ℝ) by positivity]

def wave (k : ℤ) (x : ℝ) := phase (π*k) x

@[simp] lemma wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave, phase]

@[simp] lemma norm_wave (k : ℤ) (x : ℝ) : ‖wave k x‖ = 1 := by
  simpa [wave, phase] using Complex.norm_exp_ofReal_mul_I (π*k*x)

theorem wave_add (k l : ℤ) (x : ℝ) :
    wave (k+l) x = wave k x * wave l x := by
  unfold wave phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem continuous_wave (k : ℤ) : Continuous (wave k) := by
  unfold wave phase
  fun_prop

theorem wave_neg (k : ℤ) (x : ℝ) : wave (-k) x = conj (wave k x) := by
  unfold wave phase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg, mul_neg,
    Complex.ofReal_neg, neg_mul]

def modeCost {ι : Type} (s : ℕ) (m : ι → ℤ) (a : ι → ℂ) (i : ι) :=
  weight s (m i).natAbs * ‖a i‖

theorem cost_nn {ι : Type} (s : ℕ) (m : ι → ℤ) (a : ι → ℂ) (i : ι) :
    0 ≤ modeCost s m a i := mul_nonneg (weight_pos _ _).le (norm_nonneg _)

theorem cost_dom {ι : Type} (s : ℕ) (m : ι → ℤ) (a : ι → ℂ) (i : ι) :
    ‖a i‖ ≤ modeCost s m a i :=
  le_mul_of_one_le_left (norm_nonneg _) (one_le_weight s _)

structure Expansion (s : ℕ) (f : ℝ → ℂ) (D : ℝ) where
  ι : Type
  count : Countable ι
  m : ι → ℤ
  a : ι → ℂ
  summ : Summable (modeCost s m a)
  bound : ∑' i, modeCost s m a i ≤ D
  repr : ∀ x ∈ Icc (-1:ℝ) 1, HasSum (fun i => a i * wave (m i) x) (f x)

def Budget (s : ℕ) (f : ℝ → ℂ) (D : ℝ) := Nonempty (Expansion s f D)

variable {s : ℕ} {f g : ℝ → ℂ} {D E : ℝ}

lemma Expansion.summable_norm (h : Expansion s f D) :
    Summable (fun i => ‖h.a i‖) :=
  h.summ.of_nonneg_of_le (fun _ => norm_nonneg _) (cost_dom _ _ _)

lemma Expansion.nonneg (h : Expansion s f D) : 0 ≤ D :=
  (tsum_nonneg (cost_nn s h.m h.a)).trans h.bound

lemma Budget.nonneg (h : Budget s f D) : 0 ≤ D := h.some.nonneg

lemma Budget.mono (h : Budget s f D) (hde : D ≤ E) : Budget s f E :=
  ⟨{h.some with bound := h.some.bound.trans hde}⟩

lemma Budget.congr (h : Budget s f D) (he : EqOn f g (Icc (-1:ℝ) 1)) : Budget s g D :=
  ⟨{h.some with repr := fun x hx => he hx ▸ h.some.repr x hx}⟩

lemma Budget.norm (h : Budget s f D) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : ‖f x‖ ≤ D := by
  obtain ⟨r⟩ := h
  apply le_trans _ r.bound
  apply (r.repr x hx).norm_le_of_bounded r.summ.hasSum
  intro i
  rw [norm_mul, norm_wave, mul_one]
  exact cost_dom _ _ _ _

lemma Budget.single (s : ℕ) (k : ℤ) (a : ℂ) :
    Budget s (fun x => a * wave k x) (weight s k.natAbs * ‖a‖) := by
  refine ⟨⟨Unit, inferInstance, fun _ => k, fun _ => a, (hasSum_fintype _).summable, ?_, ?_⟩⟩
  · simp [modeCost]
  · intro x _
    simp

lemma Budget.const (s : ℕ) (a : ℂ) : Budget s (fun _ => a) ‖a‖ := by
  simpa using Budget.single s 0 a

lemma Budget.add (h : Budget s f D) (h' : Budget s g E) :
    Budget s (fun x => f x + g x) (D+E) := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := h'
  letI := p.count
  letI := q.count
  let a := Sum.elim p.a q.a
  let m := Sum.elim p.m q.m
  have hs : HasSum (modeCost s m a)
      ((∑' i, modeCost s p.m p.a i) + (∑' j, modeCost s q.m q.a j)) :=
    HasSum.sum p.summ.hasSum q.summ.hasSum
  exact ⟨⟨p.ι ⊕ q.ι, inferInstance, m, a, hs.summable,
    hs.tsum_eq.trans_le (add_le_add p.bound q.bound),
    fun x hx => HasSum.sum (p.repr x hx) (q.repr x hx)⟩⟩

lemma Budget.mul (h : Budget s f D) (h' : Budget s g E) :
    Budget s (fun x => f x * g x) (D*E) := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := h'
  letI := p.count
  letI := q.count
  let a (ij : p.ι × q.ι) := p.a ij.1 * q.a ij.2
  let m (ij : p.ι × q.ι) := p.m ij.1 + q.m ij.2
  have hh := p.summ.mul_of_nonneg q.summ (cost_nn _ _ _) (cost_nn _ _ _)
  have hg (ij : p.ι × q.ι) : modeCost s m a ij ≤
      modeCost s p.m p.a ij.1 * modeCost s q.m q.a ij.2 := by
    dsimp [a, m, modeCost]
    rw [norm_mul, mul_mul_mul_comm (weight _ _) ‖_‖ (weight _ _) ‖_‖]
    exact mul_le_mul_of_nonneg_right (weight_add _ _ _) (by positivity)
  have hs := hh.of_nonneg_of_le (cost_nn _ _ _) hg
  refine ⟨⟨p.ι × q.ι, inferInstance, m, a, hs, ?_, ?_⟩⟩
  · apply (hs.tsum_le_tsum hg hh).trans
    rw [(p.summ.hasSum.mul q.summ.hasSum hh).tsum_eq]
    exact mul_le_mul p.bound q.bound (tsum_nonneg (cost_nn _ _ _)) p.nonneg
  · intro x hx
    have h1 : Summable (fun i => ‖p.a i * wave (p.m i) x‖) := by
      simpa only [norm_mul, norm_wave, mul_one] using p.summable_norm
    have h2 : Summable (fun i => ‖q.a i * wave (q.m i) x‖) := by
      simpa only [norm_mul, norm_wave, mul_one] using q.summable_norm
    apply ((p.repr x hx).mul (q.repr x hx) (h1.mul_norm h2).of_norm).congr_fun
    intro ij
    dsimp only [a, m]
    rw [wave_add]
    ring


lemma Budget.scale (h : Budget s f D) (a : ℂ) :
    Budget s (fun x => a * f x) (‖a‖ * D) :=
  (Budget.const s a).mul h

lemma Budget.neg (h : Budget s f D) : Budget s (fun x => -f x) D := by
  simpa using h.scale (-1)

lemma Budget.sub (h : Budget s f D) (h' : Budget s g E) :
    Budget s (fun x => f x - g x) (D+E) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma Budget.pow (h : Budget s f D) (n : ℕ) : Budget s (fun x => f x ^ n) (D ^ n) := by
  induction n with
  | zero => simpa using Budget.const s (1 : ℂ)
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- Expansions with summable budgets may be added absolutely. -/
lemma Budget.series {κ : Type} [Countable κ] {u : κ → ℝ → ℂ} {b : κ → ℝ}
    (hu : ∀ j, Budget s (u j) (b j)) (hb : Summable b)
    (hD : ∑' j, b j ≤ D)
    (hf : ∀ x ∈ Icc (-1:ℝ) 1, HasSum (fun j => u j x) (f x)) :
    Budget s f D := by
  classical
  let p (j : κ) := (hu j).some
  letI : ∀ j, Countable (p j).ι := fun j => (p j).count
  let a (i : Σ j, (p j).ι) := (p i.1).a i.2
  let m (i : Σ j, (p j).ι) := (p i.1).m i.2
  let e (j : κ) := ∑' k, modeCost s (p j).m (p j).a k
  have he (j : κ) : e j ≤ b j := (p j).bound
  have he' : Summable e := hb.of_nonneg_of_le (fun _ => tsum_nonneg (cost_nn _ _ _)) he
  have hs : Summable (modeCost s m a) :=
    (summable_sigma_of_nonneg (cost_nn _ _ _)).mpr ⟨fun j => (p j).summ, he'⟩
  refine ⟨⟨Σ j, (p j).ι, inferInstance, m, a, hs, ?_, ?_⟩⟩
  · rw [hs.tsum_sigma]
    exact (he'.tsum_le_tsum he hb).trans hD
  · intro x hx
    refine HasSum.sigma_of_hasSum (γ := fun j => (p j).ι)
      (f := fun i => a i * wave (m i) x) (hf x hx) ?_ ?_
    · intro j
      exact (p j).repr x hx
    apply hs.of_norm_bounded
    intro i
    rw [norm_mul, norm_wave, mul_one]
    exact cost_dom _ _ _ _


lemma Budget.ne_zero (h : Budget s f D) (hd : D ≤ 1/2)
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : 1 + f x ≠ 0 := by
  intro he
  have h' : f x = -1 := by linear_combination he
  have hn := h.norm x hx
  rw [h', norm_neg, norm_one] at hn
  linarith

lemma Budget.inverse (h : Budget s f D) (hd : D ≤ 1/2) :
    Budget s (fun x => (1+f x)⁻¹) 2 := by
  have h1 : D < 1 := by linarith
  have hs := hasSum_geometric_of_lt_one h.nonneg h1
  have hb : ∑' n : ℕ, D^n ≤ 2 := by
    rw [hs.tsum_eq, inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1-D)]
    linarith
  apply Budget.series (u := fun n : ℕ => fun x => (-f x)^n) (fun n => h.neg.pow n)
    hs.summable hb
  intro x hx
  simpa only [sub_neg_eq_add] using
    hasSum_geometric_of_norm_lt_one (ξ := -f x) (by rw [norm_neg]; exact (h.norm x hx).trans_lt h1)

lemma Budget.inverse_sub_one (h : Budget s f D) (hd : D ≤ 1/2) :
    Budget s (fun x => (1+f x)⁻¹ - 1) (D*2) := by
  apply (h.neg.mul (h.inverse hd)).congr
  intro x hx
  dsimp only
  have h0 := h.ne_zero hd x hx
  field_simp
  ring

lemma Budget.inverse_pair (h : Budget s f D) (h' : Budget s g D) (hd : D ≤ 1/2) :
    Budget s (fun x => (1+f x)⁻¹ * (1+g x)⁻¹ - 1) (6*D) := by
  have ha := ((h.inverse_sub_one hd).mul (h'.inverse hd)).add (h'.inverse_sub_one hd)
  apply (ha.mono (show D*2*2+D*2 ≤ 6*D by linarith)).congr
  intro x _
  dsimp only
  ring


theorem phase_deriv (a x : ℝ) :
    HasDerivAt (phase a) ((a:ℂ) * Complex.I * phase a x) x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := (hasDerivAt_id' (x:ℂ)).comp_ofReal
  have hh := ((h.const_mul (a:ℂ)).mul_const Complex.I).cexp
  unfold phase
  convert hh using 1
  ring

theorem wave_deriv (k : ℤ) (x : ℝ) :
    HasDerivAt (wave k) (((π*k : ℝ):ℂ) * Complex.I * wave k x) x :=
  phase_deriv _ _

theorem wave_endpoints (k : ℤ) : wave k 1 = wave k (-1) := by
  unfold wave phase
  symm
  rw [← mul_one (Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I k, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem integral_wave (k : ℤ) :
    (∫ x in (-1:ℝ)..1, wave k x) = if k=0 then (2:ℂ) else 0 := by
  split_ifs with hk
  · simp only [hk, wave_zero, intervalIntegral.integral_const]
    erw [Complex.real_smul]
    push_cast
    ring
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (-1:ℝ)) (b := 1)
        (f' := fun x => (((π*k : ℝ):ℂ) * Complex.I) * wave k x)
        (fun x _ => wave_deriv k x)
        ((continuous_const.mul (continuous_wave k)).intervalIntegrable _ _)
    erw [intervalIntegral.integral_const_mul, wave_endpoints, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)))
      Complex.I_ne_zero)

def coefficient (f : ℝ → ℂ) (k : ℤ) :=
  ∫ x in (-1:ℝ)..1, wave k x * f x

theorem Expansion.extract (p : Expansion s f D) (k : ℤ) :
    HasSum (fun i => if k + p.m i = 0 then 2 * p.a i else 0) (coefficient f k) := by
  letI := p.count
  let F (i : p.ι) (x : ℝ) := p.a i * wave (k + p.m i) x
  let μ := volume.restrict (Ioc (-1:ℝ) 1)
  have hi (i : p.ι) : Integrable (F i) μ :=
    (continuous_const.mul (continuous_wave (k + p.m i))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hs : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    have he (i : p.ι) : (∫ x, ‖F i x‖ ∂μ) = 2 * ‖p.a i‖ := by
      dsimp [F,μ]
      simp only [norm_mul, norm_wave, mul_one]
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    simp_rw [he]
    exact p.summable_norm.mul_left _
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have hF : (∫ x, ∑' i, F i x ∂μ) = coefficient f k := by
    unfold coefficient
    rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    apply HasSum.tsum_eq
    apply ((p.repr x (Ioc_subset_Icc_self hx)).mul_left (wave k x)).congr_fun
    intro i
    unfold F
    rw [wave_add]
    ring
  rw [hF] at h
  apply h.congr_fun
  intro i
  dsimp only [F, μ]
  erw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_const_mul, integral_wave]
  split_ifs <;> ring


/-- Reading any nonrepeated subset of the frequencies costs at most
twice the budget. The two is the length of the interval. -/
lemma Budget.select (h : Budget s f D) (k : ℕ → ℤ)
    (hin : Function.Injective k) (hk : ∀ n, n ≤ (k n).natAbs) (S : Finset ℕ) :
    ∑ n ∈ S, weight s n * ‖coefficient f (k n)‖ ≤ 2 * D := by
  classical
  obtain ⟨p⟩ := h
  let b (n : ℕ) (i : p.ι) :=
    if k n + p.m i = 0 then 2 * modeCost s p.m p.a i else 0
  have hb (n i) : 0 ≤ b n i := by
    unfold b
    split_ifs
    · exact mul_nonneg (by norm_num) (cost_nn _ _ _ _)
    · exact le_rfl
  have hs (n : ℕ) : Summable (b n) := by
    apply (p.summ.mul_left 2).of_nonneg_of_le (hb n)
    intro i
    dsimp only [b]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (cost_nn _ _ _ _)
  have ha (n : ℕ) : weight s n * ‖coefficient f (k n)‖ ≤ ∑' i, b n i := by
    have hw : ‖(weight s n : ℂ)‖ = weight s n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos _ _)]
    rw [← hw, ← norm_mul]
    apply ((p.extract (k n)).mul_left _).norm_le_of_bounded (hs n).hasSum
    intro i
    unfold b
    split_ifs with he
    · rw [norm_mul, hw, norm_mul, Complex.norm_ofNat]
      unfold modeCost
      rw [mul_left_comm (weight s n)]
      have hm : p.m i = -(k n) := by omega
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply weight_mono
      rw [hm, Int.natAbs_neg]
      exact hk n
    · simp
  have hd (i : p.ι) : ∑ n ∈ S, b n i ≤ 2 * modeCost s p.m p.a i := by
    by_cases he : ∃ n ∈ S, k n + p.m i = 0
    · obtain ⟨n, hn, he⟩ := he
      rw [Finset.sum_eq_single_of_mem n hn]
      · simp [b, he]
      intro j _ hjn
      have hne : k j + p.m i ≠ 0 := fun hz => hjn (hin (add_right_cancel (hz.trans he.symm)))
      simp [b, hne]
    · push Not at he
      rw [Finset.sum_eq_zero (fun n hn => if_neg (he n hn) : ∀ n ∈ S, b n i = 0)]
      exact mul_nonneg (by norm_num) (cost_nn _ _ _ _)
  apply (Finset.sum_le_sum (fun n _ => ha n)).trans
  rw [← Summable.tsum_finsetSum (f := b) (fun n _ => hs n)]
  have ht : Summable (fun i => ∑ n ∈ S, b n i) :=
    (p.summ.mul_left 2).of_nonneg_of_le (fun i => Finset.sum_nonneg (fun n _ => hb n i)) hd
  apply (ht.tsum_le_tsum hd (p.summ.mul_left 2)).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left p.bound (by norm_num)


#print axioms Budget.series
#print axioms Budget.inverse_pair
#print axioms Budget.select

end
end AbsoluteMoment.Atomic.Side
