import CentralShape
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Uniform derivative bounds for the scaled factors

Only derivatives in the last coordinate enter the Fourier estimates.
Joint smoothness on the parameter box gives uniform bounds. Rescaling
the spatial coordinate by W ≥ 1 preserves them.
-/

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate ContDiff
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open Construction ReturnBridge


/-- A global bound on derivatives of all orders through N. -/
structure Regular (N : ℕ) (C : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < C
  smooth : ContDiff ℝ N f
  bound : ∀ i ≤ N, ∀ x, |iteratedDeriv i f x| ≤ C

/-- The function vanishes on a neighborhood of each point outside the open
window. -/
structure Localized (N : ℕ) (W C : ℝ) (f : ℝ → ℝ) : Prop extends Regular N C f where
  outside : ∀ x, W ≤ |x| → f =ᶠ[𝓝 x] (fun _ => 0)

variable {b C W : ℝ} {N : ℕ} {f : ℝ → ℝ}

lemma cd_le {i n : ℕ} (hi : i ≤ n) : (i:WithTop ℕ∞) ≤ (n:WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr (ENat.coe_le_coe.mpr hi)

lemma cd_inf (i : ℕ) : (i:WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma Regular.restrict (h : Regular N C f) {n : ℕ} (hn : n ≤ N) : Regular n C f :=
  ⟨h.pos, h.smooth.of_le (cd_le hn), fun i hi => h.bound i (hi.trans hn)⟩

lemma Regular.reflect (h : Regular N C f) : Regular N C (fun x => f (-x)) := by
  refine ⟨h.pos,h.smooth.comp (by fun_prop),?_⟩
  intro i hi x
  rw [iteratedDeriv_comp_neg, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact h.bound i hi _

lemma Localized.reflect (h : Localized N W C f) : Localized N W C (fun x => f (-x)) := by
  refine ⟨h.toRegular.reflect,?_⟩
  intro x hx
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 x) (𝓝 (-x)) := continuous_neg.tendsto x
  exact (h.outside (-x) (by simpa using hx)).comp_tendsto hn

lemma Regular.stretch (h : Regular N C f) (hW : 1 ≤ W) :
    Regular N C (stretch f W) := by
  have hw : 0 < W := zero_lt_one.trans_le hW
  have he : Central.stretch f W = fun x => f (W⁻¹*x) := by
    funext x
    rw [Central.stretch, inv_mul_eq_div]
  rw [he]
  refine ⟨h.pos,h.smooth.comp (by fun_prop),?_⟩
  intro i hi x
  rw [iteratedDeriv_comp_const_mul (h.smooth.of_le (cd_le hi)), abs_mul,
    abs_pow, abs_of_pos (inv_pos.mpr hw)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (inv_pos.mpr hw).le (inv_le_one_of_one_le₀ hW))).trans (h.bound i hi _)

lemma Localized.stretch (h : Localized N 1 C f) (hW : 1 ≤ W) :
    Localized N W C (stretch f W) := by
  refine ⟨h.toRegular.stretch hW,?_⟩
  intro x hx
  have hw : 0 < W := zero_lt_one.trans_le hW
  have hd : 1 ≤ |x/W| := by rw [abs_div, abs_of_pos hw, one_le_div hw]; exact hx
  exact (h.outside _ hd).comp_tendsto ((continuous_id.div_const W).tendsto x)

private lemma last_smooth (F : (ℝ × ℝ) → ℝ → ℝ) {u : Domain}
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) u) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun t : Domain => iteratedDeriv n (F t.1) t.2) u := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    let G : Domain → ℝ → ℝ := fun t x => iteratedDeriv n (F t.1) x
    have hc : ContDiffAt ℝ ∞ (Function.uncurry G) (u,u.2) :=
      ih.comp (f := fun t : Domain × ℝ => (t.1.1,t.2)) (u,u.2) (by fun_prop)
    have hd : ContDiffAt ℝ ∞ (fun t : Domain => fderiv ℝ (G t) t.2) u :=
      ContDiffAt.fderiv (f := G) (g := Prod.snd) hc contDiffAt_snd (by simp)
    simp only [iteratedDeriv_succ]
    exact hd.clm_apply (g := fun _ => 1) contDiffAt_const

private lemma compact_bound (F : (ℝ × ℝ) → ℝ → ℝ)
    (ha : ∀ q ∈ box b, ∀ x ∈ Icc (-1:ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry F) (q,x))
    (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n ≤ N, ∀ q ∈ box b, ∀ x ∈ Icc (-1:ℝ) 1,
      |iteratedDeriv n (F q) x| ≤ C := by
  have he (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ q ∈ box b, ∀ x ∈ Icc (-1:ℝ) 1,
      |iteratedDeriv n (F q) x| ≤ C := by
    have hk : IsCompact (box b ×ˢ Icc (-1:ℝ) 1) := (box_compact b).prod isCompact_Icc
    have hc : ContinuousOn (fun t : Domain => iteratedDeriv n (F t.1) t.2)
        (box b ×ˢ Icc (-1:ℝ) 1) :=
      fun t ht => (last_smooth F (ha t.1 ht.1 t.2 ht.2) n).continuousAt.continuousWithinAt
    obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hc
    refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),fun q hq x hx => ?_⟩
    exact (Real.norm_eq_abs _).symm.trans_le
      ((hA (q,x) ⟨hq,hx⟩).trans (le_max_right _ _))
  induction N with
  | zero =>
    obtain ⟨A,hA,h⟩ := he 0
    exact ⟨A,hA,fun n hn => by rw [show n = 0 by omega]; exact h⟩
  | succ N ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,_,h'⟩ := he (N+1)
    refine ⟨max A B,hA.trans_le (le_max_left _ _),fun n hn q hq x hx => ?_⟩
    rcases hn.eq_or_lt with rfl | hlt
    · exact (h' q hq x hx).trans (le_max_right _ _)
    · exact (h n (by omega) q hq x hx).trans (le_max_left _ _)

theorem family_bound (F : (ℝ × ℝ) → ℝ → ℝ)
    (ha : ∀ q ∈ box b, ∀ x ∈ Icc (-1:ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry F) (q,x))
    (hz : ∀ q x, 3/4 ≤ x^2 → F q x = 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ box b, ∀ W : ℝ, 1 ≤ W → Localized N W C (stretch (F q) W) := by
  obtain ⟨C,hC,h⟩ := compact_bound F ha N
  refine ⟨C,hC,?_⟩
  intro q hq W hW
  have hout (x : ℝ) (hx : 1 ≤ |x|) : F q =ᶠ[𝓝 x] (fun _ => 0) := by
    have hsq : 3/4 < x^2 := by
      have := pow_le_pow_left₀ zero_le_one hx 2
      rw [sq_abs] at this
      linarith
    filter_upwards [((continuous_id.pow 2).tendsto x).eventually
      (lt_mem_nhds hsq)] with y hy
    exact hz q y hy.le
  refine Localized.stretch ⟨⟨hC,?_,?_⟩,hout⟩ hW
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    rcases le_total 1 |x| with hx | hx
    · exact contDiffAt_const.congr_of_eventuallyEq (hout x hx)
    · have hs := (ha q hq x (abs_le.mp hx)).comp (f := fun t : ℝ => (q,t)) x (by fun_prop)
      exact hs.of_le (cd_inf _)
  · intro i hi x
    rcases le_total 1 |x| with hx | hx
    · rw [(hout x hx).iteratedDeriv_eq i, iteratedDeriv_const, ite_self, abs_zero]
      exact hC.le
    · exact h i hi q hq x (abs_le.mp hx)


theorem cutoff_uniform (N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ W : ℝ, 1 ≤ W → Localized N W C (stretch cutoff W) := by
  obtain ⟨C,hC,hf⟩ := family_bound (b := 1) (fun _ => cutoff)
    (fun _ _ _ _ => cutoff_smooth.contDiffAt.comp _ contDiffAt_snd)
    (fun _ _ hx => cutoff_zero hx) N
  exact ⟨C,hC,hf (0,0) ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩⟩

/-- The compact parameter box yields a derivative bound independent of β, γ and
W. -/
theorem Branch.shape_uniform {J R : ℝ} {p : ℕ} {D : ℝ → ℝ}
    (h : Branch J p D R) (N : ℕ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ q ∈ box b, ∀ W : ℝ, 1 ≤ W →
      Localized N W C (stretch (shape p D q) W) := by
  obtain ⟨b,hb,ha⟩ := h.shape_regular
  obtain ⟨C,hC,hf⟩ := family_bound _ ha (fun q _ hx => shape_zero hx p D q) N
  exact ⟨b,C,hb,hC,hf⟩

end AbsoluteMoment.Atomic.Central

