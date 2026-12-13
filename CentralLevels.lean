import CentralProfile

/-!
# From analytic radii to all superlevels

The supremum of each positive half-interval is a measurable radius.
Below T this radius equals the analytic solution. Above the cutoff
its lower bound and the global support estimate control the residual.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section

namespace AbsoluteMoment.Atomic.Central


def superlevel (Φ : ℝ → ℝ) (u : ℝ) := {w : ℝ | 0 ≤ w ∧ Real.exp (-u) < Φ w}
/-- Radius of the positive half of a superlevel set, including levels affected by
the cutoff. -/
def actual (Φ : ℝ → ℝ) (u : ℝ) := sSup (superlevel Φ u)

variable {J R κ T : ℝ} {p : ℕ} {D : ℝ → ℝ}

lemma Data.upper (h : Data J p D R κ T) (u : ℝ) :
    ∀ w ∈ superlevel (profile J D κ T) u, w ≤ 2*√T := by
  intro w hw
  by_contra! hgt
  have he := hw.2
  rw [h.support (hgt.le.trans (le_abs_self w))] at he
  exact not_lt_of_ge (Real.exp_pos _).le he

lemma Data.actual_le (h : Data J p D R κ T) (u : ℝ) :
    actual (profile J D κ T) u ≤ 2*√T := Real.sSup_le (h.upper u) (by positivity)

lemma Data.actual_mono (h : Data J p D R κ T) :
    Monotone (actual (profile J D κ T)) := by
  intro u v huv
  refine Real.sSup_le ?_ (Real.sSup_nonneg (fun _ hw => hw.1))
  intro w hw
  exact le_csSup ⟨_,h.upper v⟩ ⟨hw.1,
    lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg huv)) hw.2⟩

private lemma Data.actual_lt (h : Data J p D R κ T) {w u : ℝ}
    (hw : Real.exp (-u) < profile J D κ T w) : |w| < actual (profile J D κ T) u := by
  have he : Real.exp (-u) < profile J D κ T |w| := by simpa [profile, sq_abs] using hw
  have hh : ∀ᶠ x in 𝓝 |w|, Real.exp (-u) < profile J D κ T x :=
    (h.continuous.tendsto |w|).eventually (lt_mem_nhds he)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hh
  have ha : |w| < |w| + ε/2 := by linarith
  exact lt_csSup_of_lt ⟨_,h.upper u⟩ ⟨(abs_nonneg w).trans ha.le,
    hball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)⟩ ha

lemma Data.actual_pos (h : Data J p D R κ T) {u : ℝ} (hu : 0 < u) :
    0 < actual (profile J D κ T) u := by
  have he : Real.exp (-u) < profile J D κ T 0 := by
    rw [h.origin, Real.exp_lt_one_iff]
    exact neg_neg_of_pos hu
  simpa using h.actual_lt he

lemma Data.layers (h : Data J p D R κ T) :
    Layers (profile J D κ T) (actual (profile J D κ T)) := by
  refine ⟨h.continuous, fun _ => profileY_nonneg _ _ _ _ _, h.gaussian,
    fun _ hu => h.actual_pos hu, ?_, ?_⟩
  · intro u _
    apply Real.sSup_le _ (by positivity)
    exact fun w hw => (le_abs_self w).trans
      (gaussian_lt.mp (hw.2.trans_le (h.gaussian w))).le
  · intro u hu w
    refine ⟨fun hw => h.actual_lt hw,fun hw => ?_⟩
    have hne : (superlevel (profile J D κ T) u).Nonempty :=
      ⟨0,le_rfl, by rw [h.origin, Real.exp_lt_one_iff]; exact neg_neg_of_pos hu⟩
    obtain ⟨x,hx,hxw⟩ := exists_lt_of_lt_csSup hne hw
    have hs : w^2/2 ≤ x^2/2 := by
      have := pow_le_pow_left₀ (abs_nonneg w) hxw.le 2
      rw [sq_abs] at this
      linarith
    exact hx.2.trans_le (h.profileY_anti (show 0 ≤ w^2/2 by positivity)
      (show 0 ≤ x^2/2 by positivity) hs)

lemma Data.actual_eq (h : Data J p D R κ T) {u : ℝ} (hu : 0 < u) (hu' : u ≤ T) :
    actual (profile J D κ T) u = radius J κ u := by
  apply le_antisymm
  · by_contra! hlt
    have hp : 0 < radius J κ u := by
      rw [← abs_zero, ← h.level hu hu' 0, h.origin, Real.exp_lt_one_iff]
      exact neg_neg_of_pos hu
    have hlt' := (h.layers.level u hu (radius J κ u)).mpr
      ((abs_of_pos hp).trans_lt hlt)
    exact lt_irrefl _ ((abs_of_pos hp).symm.trans_lt ((h.level hu hu' _).mp hlt'))
  · by_contra! hlt
    have hp := h.actual_pos hu
    have hlt' := (h.level hu hu' _).mpr ((abs_of_pos hp).trans_lt hlt)
    exact lt_irrefl _ ((abs_of_pos hp).symm.trans_lt ((h.layers.level u hu _).mp hlt'))

lemma Data.volterra (h : Data J p D R κ T) {u : ℝ} (hu : 0 < u) (hu' : u ≤ T) :
    gap (actual (profile J D κ T)) u =
      κ / Real.Gamma J * volterra J (actual (profile J D κ T)) u :=
  radius_equation h.branch.Jge κ hu
    (h.branch.small _ (h.mem hu.le (by linarith))) (fun _ hs hsu => h.actual_eq hs (hsu.trans hu'))

lemma Data.actual_one_le (h : Data J p D R κ T) {u : ℝ} (hu : 1 < u) :
    1 ≤ actual (profile J D κ T) u := by
  apply le_csSup ⟨_,h.upper u⟩
  refine ⟨zero_le_one,?_⟩
  have he : (1:ℝ)^2/2 ≤ T := by linarith [h.large]
  rw [profile, h.profileY_eq he, Real.exp_lt_exp, neg_lt_neg_iff, exponent]
  have hb := h.branch.bound _ (h.mem (show 0 ≤ (1:ℝ)^2/2 by norm_num) (by linarith))
  nlinarith

/-- Substitute the analytic radii up to 56 log σ and bound every remaining level.
The estimate holds for each positive integer n. -/
theorem Data.equation {σ : ℝ} (h : Data J p D R κ T)
    (hT : T = 64*Real.log σ) (hk : κ*(2*√T) ≤ 1)
    (hσ : 1 ≤ σ) (hC : 4*(2^J+1) ≤ σ^3) (n : ℕ) (hn : 0 < n) :
    |(∫ w, centralKernel (profile J D κ T) n w) +
      κ * (n:ℝ)^(-J) * (∫ w, profile J D κ T w ^ n)| ≤ 1/σ^(25*n) := by
  refine h.layers.cancellation h.actual_mono.measurable (fun s _ => h.actual_le s)
    (by omega) h.germ (by linarith [h.branch.Jge]) h.pos.le hk hσ hC ?_ ?_ hn
  · exact fun _ hu hu' => h.volterra hu (by linarith)
  · exact fun _ hu => h.actual_one_le (by linarith [h.large])

end AbsoluteMoment.Atomic.Central

