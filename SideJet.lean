import SideSequence

/-!
# Uniform derivative bounds and repeated integration by parts

A jet records uniform bounds only on the fixed open interval (-2, 2).
This allows the denominator in the oscillatory estimate to be defined
locally, with control at both endpoints of the integration interval.
-/

namespace AbsoluteMoment.Atomic.Side

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section
open scoped ContDiff

def band := Ioo (-2 : ℝ) 2

theorem small_band : Icc (-1 : ℝ) 1 ⊆ band := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem uSmall_band : uIcc (-1 : ℝ) 1 ⊆ band := by
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact small_band

variable {P : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure UBase (f : P → ℝ → E) : Prop where
  cont : ∀ p, ContinuousOn (f p) band
  bound : ∃ C : ℝ, 0 < C ∧ ∀ p, ∀ t ∈ band, ‖f p t‖ ≤ C

def UJet : ℕ → (P → ℝ → E) → Prop
  | 0, f => UBase f
  | n + 1, f => UBase f ∧ ∃ d : P → ℝ → E,
      (∀ p, ∀ t ∈ band, HasDerivAt (f p) (d p t) t) ∧ UJet n d

variable {n : ℕ} {f g : P → ℝ → E}

theorem UJet.base (hf : UJet n f) : UBase f := by
  cases n with
  | zero => exact hf
  | succ n => exact hf.1

theorem UJet.lower (hf : UJet (n+1) f) : UJet n f := by
  induction n generalizing f with
  | zero => exact hf.1
  | succ n ih =>
    obtain ⟨b, d, hd, jd⟩ := hf
    exact ⟨b, d, hd, ih jd⟩

theorem UJet.const {c : P → E} (n : ℕ) (hc : ∃ C : ℝ, ∀ p, ‖c p‖ ≤ C) :
    UJet n (fun p _ => c p) := by
  have h0 : UBase (fun (p : P) (_ : ℝ) => c p) := by
    obtain ⟨C,hC⟩ := hc
    exact ⟨fun _ => continuousOn_const, ⟨max C 1, by positivity,
      fun p _ _ => (hC p).trans (le_max_left _ _)⟩⟩
  induction n generalizing c with
  | zero => exact h0
  | succ n ih =>
    exact ⟨h0, fun _ _ => 0, fun _ _ _ => hasDerivAt_const _ _,
      ih ⟨0, by simp⟩ ⟨fun _ => continuousOn_const, 1, by norm_num, by simp⟩⟩

theorem UJet.fixed (n : ℕ) {u : ℝ → E} (hu : ContDiff ℝ ∞ u) :
    UJet n (fun _ : P => u) := by
  have h0 : UBase (fun _ : P => u) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-2:ℝ) 2) hu.continuous.continuousOn
    exact ⟨fun _ => hu.continuous.continuousOn, ⟨max C 1, by positivity,
      fun _ t ht => (hC t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)⟩⟩
  induction n generalizing u with
  | zero => exact h0
  | succ n ih =>
    refine ⟨h0, fun _ => deriv u, fun _ t _ =>
      ((hu.differentiable (by simp)) t).hasDerivAt, ?_⟩
    have hd : ContDiff ℝ ∞ (deriv u) := ContDiff.deriv' (by simpa using hu)
    apply ih hd
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-2:ℝ) 2) hd.continuous.continuousOn
    exact ⟨fun _ => hd.continuous.continuousOn, ⟨max C 1, by positivity,
      fun _ t ht => (hC t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)⟩⟩

theorem UJet.add (hf : UJet n f) (hg : UJet n g) :
    UJet n (fun p t => f p t + g p t) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨C,hC,bc⟩ := hf.base.bound
    obtain ⟨D,hD,bd⟩ := hg.base.bound
    exact ⟨fun p => (hf.base.cont p).add (hg.base.cont p), C+D, by positivity,
      fun p t ht => (norm_add_le _ _).trans (add_le_add (bc p t ht) (bd p t ht))⟩
  | succ n ih =>
    have hb := (ih hf.lower hg.lower).base
    obtain ⟨-,df,df',jf⟩ := hf
    obtain ⟨-,dg,dg',jg⟩ := hg
    exact ⟨hb, _, fun p t ht => (df' p t ht).add (dg' p t ht), ih jf jg⟩

theorem UJet.neg (hf : UJet n f) : UJet n (fun p t => -f p t) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C,hC,bc⟩ := hf.base.bound
    exact ⟨fun p => (hf.base.cont p).neg, C,hC, fun p t ht => by
      simpa only [norm_neg] using bc p t ht⟩
  | succ n ih =>
    have hb := (ih hf.lower).base
    obtain ⟨-,df,df',jf⟩ := hf
    exact ⟨hb, _, fun p t ht => (df' p t ht).neg, ih jf⟩

theorem UJet.cast {f : P → ℝ → ℝ} (hf : UJet n f) :
    UJet n (fun p t => (f p t : ℂ)) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C,hC,bc⟩ := hf.base.bound
    exact ⟨fun p => Complex.continuous_ofReal.comp_continuousOn (hf.base.cont p), C,hC,
      fun p t ht => by simpa only [Complex.norm_real] using bc p t ht⟩
  | succ n ih =>
    have hb := (ih hf.lower).base
    obtain ⟨-,df,df',jf⟩ := hf
    exact ⟨hb,_,fun p t ht => (df' p t ht).ofReal_comp, ih jf⟩


section Field

variable {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
  {f g : P → ℝ → K}

theorem UJet.mul (hf : UJet n f) (hg : UJet n g) :
    UJet n (fun p t => f p t * g p t) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨C,hC,bc⟩ := hf.base.bound
    obtain ⟨D,hD,bd⟩ := hg.base.bound
    refine ⟨fun p => (hf.base.cont p).mul (hg.base.cont p), C*D, by positivity,
      fun p t ht => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (bc p t ht) (bd p t ht) (norm_nonneg _) hC.le
  | succ n ih =>
    have hb := (ih hf.lower hg.lower).base
    obtain ⟨df,df',jf⟩ := hf.2
    obtain ⟨dg,dg',jg⟩ := hg.2
    exact ⟨hb, _, fun p t ht => (df' p t ht).mul (dg' p t ht),
      (ih jf hg.lower).add (ih hf.lower jg)⟩

theorem UJet.inv (hf : UJet n f) {c : ℝ} (hc : 0 < c)
    (hl : ∀ p, ∀ t ∈ band, c ≤ ‖f p t‖) :
    UJet n (fun p t => (f p t)⁻¹) := by
  have hn (p : P) (t : ℝ) (ht : t ∈ band) : f p t ≠ 0 :=
    norm_pos_iff.mp (hc.trans_le (hl p t ht))
  induction n with
  | zero =>
    refine ⟨fun p => (hf.base.cont p).inv₀ (hn p), c⁻¹, by positivity,
      fun p t ht => ?_⟩
    rw [norm_inv]
    exact one_div_le_one_div_of_le hc (hl p t ht) |>.trans_eq (one_div _)
      |>.trans' (le_of_eq (one_div _).symm)
  | succ n ih =>
    have hi := ih hf.lower
    obtain ⟨df,df',jf⟩ := hf.2
    refine ⟨hi.base, _, ?_, (jf.neg.mul hi).mul hi⟩
    intro p t ht
    have h := (hasDerivAt_inv (hn p t ht)).comp t (df' p t ht)
    simp only [Function.comp_def, sq, mul_inv, neg_mul] at h ⊢
    convert h using 1
    ring

end Field

/-- The amplitude vanishes away from a closed subset of the interior.
The differential equation for the phase is required only on this set. -/
def Vanishes (D : Set ℝ) (A : P → ℝ → ℂ) : Prop :=
  ∀ p, ∀ x ∈ band, x ∉ D → A p x = 0

def Test (D : Set ℝ) (L : ℝ → ℂ) (w : ℝ) (F : ℝ → ℂ) : Prop :=
  (∀ t ∈ Icc (-1:ℝ) 1, ‖F t‖ ≤ 1) ∧
    ∃ F' : ℝ → ℂ, (∀ t ∈ uIcc (-1:ℝ) 1, HasDerivAt F (F' t) t) ∧
      IntervalIntegrable F' volume (-1:ℝ) 1 ∧
      ∀ t ∈ D, F' t = (w:ℂ) * L t * F t

variable {D : Set ℝ} {A L : P → ℝ → ℂ} {c : ℝ}

theorem Vanishes.derive (hD : IsClosed D) (hA : Vanishes D A)
    {B : P → ℝ → ℂ} (hB : ∀ p, ∀ t ∈ band, HasDerivAt (A p) (B p t) t) :
    Vanishes D B := by
  intro p t ht hn
  have he : A p =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht, hD.isOpen_compl.mem_nhds hn] with x hx hnx
    exact hA p x hx hnx
  exact (hB p t ht).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem uniform_test_bound (ha : UBase A) :
    ∃ C : ℝ, 0 < C ∧ ∀ p (F : ℝ → ℂ), (∀ t ∈ Icc (-1:ℝ) 1, ‖F t‖ ≤ 1) →
      ‖∫ t in (-1:ℝ)..1, F t * A p t‖ ≤ C := by
  obtain ⟨M,hM,bM⟩ := ha.bound
  refine ⟨M*|1-(-1:ℝ)|, by simpa using mul_pos hM (by norm_num : 0 < |1-(-1:ℝ)|),
    fun p F hF => intervalIntegral.norm_integral_le_of_norm_le_const ?_⟩
  intro t ht
  rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
  have ht' : t ∈ Icc (-1:ℝ) 1 := Ioc_subset_Icc_self ht
  rw [norm_mul]
  exact (mul_le_mul (hF t ht') (bM p t (small_band ht')) (norm_nonneg _) zero_le_one).trans
    (one_mul M).le


theorem uniform_test_pow (hD : IsClosed D) (hs : D ⊆ Ioo (-1:ℝ) 1)
    (ha : UJet n A) (hv : Vanishes D A) (hl : UJet n L)
    (hc : 0 < c) (hn : ∀ p, ∀ t ∈ band, c ≤ ‖L p t‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ p (w : ℝ) (F : ℝ → ℂ), Test D (L p) w F →
      |w|^n * ‖∫ t in (-1:ℝ)..1, F t * A p t‖ ≤ C := by
  induction n generalizing A with
  | zero =>
    obtain ⟨C,hC,bC⟩ := uniform_test_bound ha.base
    exact ⟨C,hC,fun p _ F h => by simpa using bC p F h.1⟩
  | succ n ih =>
    let H := fun p t => A p t * (L p t)⁻¹
    have hH : UJet (n+1) H := ha.mul (hl.inv hc hn)
    have vH : Vanishes D H := fun p t ht hd => by simp [H, hv p t ht hd]
    obtain ⟨d,hd,jd⟩ := hH.2
    obtain ⟨C,hC,bC⟩ := ih jd (vH.derive hD hd) hl.lower
    refine ⟨C,hC,?_⟩
    intro p w F hF
    have hi := bC p w F hF
    obtain ⟨-,F',hF',iF',eF'⟩ := hF
    have eq : (w:ℂ) * (∫ t in (-1:ℝ)..1, F t * A p t) =
        -(∫ t in (-1:ℝ)..1, F t * d p t) := by
      calc
        _ = ∫ t in (-1:ℝ)..1, H p t * F' t := by
          erw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro t ht
          have ht' := uSmall_band ht
          by_cases h : t ∈ D
          · have h0 : L p t ≠ 0 := norm_pos_iff.mp (hc.trans_le (hn p t ht'))
            simp only [H, eF' t h]
            field_simp
          · simp [H, hv p t ht' h]
        _ = _ := by
          erw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
            (fun t ht => hd p t (uSmall_band ht)) hF'
            ((jd.base.cont p).mono uSmall_band).intervalIntegrable iF']
          have hpos : (1:ℝ) ∉ D := fun h => lt_irrefl _ (hs h).2
          have hneg : (-1:ℝ) ∉ D := fun h => lt_irrefl _ (hs h).1
          rw [vH p _ (by norm_num [band]) hpos, vH p _ (by norm_num [band]) hneg]
          simp only [zero_mul, sub_zero, zero_sub]
          congr 1
          apply intervalIntegral.integral_congr
          exact fun t _ => mul_comm _ _
    have hh := congrArg norm eq
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg] at hh
    rw [pow_succ, mul_assoc, hh]
    exact hi

theorem uniform_test_decay (hD : IsClosed D) (hs : D ⊆ Ioo (-1:ℝ) 1)
    (ha : UJet n A) (hv : Vanishes D A) (hl : UJet n L)
    (hc : 0 < c) (hn : ∀ p, ∀ t ∈ band, c ≤ ‖L p t‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ p (w : ℝ) (F : ℝ → ℂ), Test D (L p) w F →
      ‖∫ t in (-1:ℝ)..1, F t * A p t‖ ≤ C / (1 + |w|)^n := by
  obtain ⟨C,hC,bC⟩ := uniform_test_pow hD hs ha hv hl hc hn
  obtain ⟨M,hM,bM⟩ := uniform_test_bound ha.base
  refine ⟨2^n * max C M, by positivity, ?_⟩
  intro p w F hF
  rw [le_div_iff₀ (by positivity), mul_comm]
  rcases le_total |w| 1 with hw | hw
  · refine mul_le_mul ?_ ((bM p F hF.1).trans (le_max_right _ _)) (norm_nonneg _)
      (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · calc
      _ ≤ (2*|w|)^n * ‖∫ t in (-1:ℝ)..1, F t * A p t‖ := by
        gcongr
        linarith
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((bC p w F hF).trans (le_max_left _ _)) (by positivity)

@[simp] theorem phase_unit (a x : ℝ) : ‖phase a x‖ = 1 := by
  simpa [phase] using Complex.norm_exp_ofReal_mul_I (a*x)

theorem phase_continuous (a : ℝ) : Continuous (phase a) := by
  unfold phase
  fun_prop

theorem phase_test (w : ℝ) (D : Set ℝ) :
    Test D (fun _ => Complex.I) w (phase w) := by
  exact ⟨by simp, _, fun t _ => phase_deriv _ t,
    (continuous_const.mul (phase_continuous w)).intervalIntegrable _ _, fun _ _ => rfl⟩

theorem uniform_phase_decay (hD : IsClosed D) (hs : D ⊆ Ioo (-1:ℝ) 1)
    (ha : UJet n A) (hv : Vanishes D A) :
    ∃ C : ℝ, 0 < C ∧ ∀ p (w : ℝ),
      ‖∫ t in (-1:ℝ)..1, phase w t * A p t‖ ≤ C / (1 + |w|)^n := by
  obtain ⟨C,hC,bC⟩ := uniform_test_decay hD hs ha hv
    (UJet.fixed n (contDiff_const (c := Complex.I))) zero_lt_one (by simp)
  exact ⟨C,hC,fun p w => bC p w _ (phase_test _ _)⟩

#print axioms uniform_test_decay

end
end AbsoluteMoment.Atomic.Side

