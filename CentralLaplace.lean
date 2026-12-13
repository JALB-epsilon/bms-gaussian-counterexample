import CentralLayers

/-!
# Laplace transform for the central Volterra equation

The fractional convolution is unnormalized. Its Laplace multiplier is
Γ(J) r^(-J) for r > 0. Positivity of the radii gives a direct bound on
the discounted integral in terms of the radius of the window.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section

namespace AbsoluteMoment.Atomic.Central

/-- Fractional convolution on positive arguments. -/
def volterra (J : ℝ) (V : ℝ → ℝ) (u : ℝ) :=
  ∫ s in Ioo 0 u, (u-s)^(J-1) * V s

variable {J r W : ℝ} {V : ℝ → ℝ}

lemma volterra_nonneg (hV : ∀ s, 0 < s → 0 < V s) (J u : ℝ) :
    0 ≤ volterra J V u := by
  apply setIntegral_nonneg measurableSet_Ioo
  intro s hs
  exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (hV s hs.1).le

lemma laplace_bound (hm : Measurable V) (hp : ∀ s, 0 < s → 0 < V s)
    (hb : ∀ s, 0 < s → V s ≤ W) (hr : 0 < r) :
    IntegrableOn (fun s => Real.exp (-r*s) * V s) (Ioi (0:ℝ)) ∧
      (∫ s in Ioi (0:ℝ), Real.exp (-r*s) * V s) ≤ W / r := by
  have hn := neg_neg_of_pos hr
  have hi := (integrableOn_exp_mul_Ioi hn 0).mul_const W
  have hu : (fun s => Real.exp (-r*s) * V s) ≤ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun s => Real.exp (-r*s) * W) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le
  have hi' : IntegrableOn (fun s => Real.exp (-r*s) * V s) (Ioi (0:ℝ)) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu] with s hs hs'
    rwa [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hp s hs).le)]
  refine ⟨hi', (integral_mono_ae hi' hi hu).trans_eq ?_⟩
  rw [integral_mul_const, integral_exp_mul_Ioi hn]
  simp
  ring

private lemma laplace_shift (hJ : 0 < J) (hr : 0 < r) (s : ℝ) :
    (∫ u in Ioi s, (u-s)^(J-1) * Real.exp (-r*u)) =
      r^(-J) * Real.Gamma J * Real.exp (-r*s) := by
  let F : ℝ → ℝ := fun t => t^(J-1) * Real.exp (-(r*t))
  have he : (Ioi s).indicator (fun u => (u-s)^(J-1) * Real.exp (-r*u)) =
      fun u => (Ioi 0).indicator F (u-s) * Real.exp (-r*s) := by
    funext u
    simp only [indicator_apply, mem_Ioi, sub_pos, F]
    split_ifs
    · rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · simp
  rw [← integral_indicator measurableSet_Ioi, he, integral_mul_const,
      integral_sub_right_eq_self, integral_indicator measurableSet_Ioi]
  dsimp [F]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hJ hr, one_div, Real.inv_rpow hr.le,
    Real.rpow_neg hr.le]

/-- The transform of the positive fractional convolution is Γ(J)r⁻ᴶ times the
transform of V. The statement includes absolute integrability. -/
theorem laplace_volterra (hJ : 0 < J) (hr : 0 < r) (hm : Measurable V)
    (hp : ∀ s, 0 < s → 0 < V s) (hb : ∀ s, 0 < s → V s ≤ W) :
    IntegrableOn (fun u => Real.exp (-r*u) * volterra J V u) (Ioi (0:ℝ)) ∧
      (∫ u in Ioi (0:ℝ), Real.exp (-r*u) * volterra J V u) =
        r^(-J) * Real.Gamma J * (∫ s in Ioi (0:ℝ), Real.exp (-r*s) * V s) := by
  let F (s u : ℝ) := if s < u then Real.exp (-r*u) * ((u-s)^(J-1) * V s) else 0
  have hmeas : Measurable (Function.uncurry F) := by
    apply Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    · exact (show Measurable (fun p : ℝ × ℝ => Real.exp (-r*p.2)) by fun_prop).mul
        (((measurable_snd.sub measurable_fst).pow_const (J-1)).mul (hm.comp measurable_fst))
    · exact measurable_const
  have hrow : ∀ s : ℝ, 0 < s → (∫ u in Ioi (0:ℝ), F s u) =
      r^(-J) * Real.Gamma J * (Real.exp (-r*s) * V s) := by
    intro s hs
    have he : F s = (Ioi s).indicator
        (fun u => ((u-s)^(J-1) * Real.exp (-r*u)) * V s) := by
      funext u
      simp only [F, indicator_apply, mem_Ioi]
      split_ifs <;> ring
    rw [he, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right hs.le, integral_mul_const, laplace_shift hJ hr]
    ring
  have hcol : ∀ u : ℝ, (∫ s in Ioi (0:ℝ), F s u) =
      Real.exp (-r*u) * volterra J V u := by
    intro u
    have he : (fun s => F s u) = (Iio u).indicator
        (fun s => Real.exp (-r*u) * ((u-s)^(J-1) * V s)) := by
      funext s
      simp only [F, indicator_apply, mem_Iio]
    rw [he, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      integral_const_mul]
    rfl
  have hpr : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      apply Integrable.of_integral_ne_zero
      simp only [Function.uncurry_apply_pair, hrow s hs]
      have : 0 < V s := hp s hs
      positivity
    · refine (((laplace_bound hm hp hb hr).1).const_mul (r^(-J)*Real.Gamma J)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hp' (u : ℝ) : 0 ≤ F s u := by
        unfold F
        split_ifs with h
        · exact mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr h.le) _) (hp s hs).le)
        · exact le_rfl
      simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hp' _), hrow s hs]
  have hc : (fun u : ℝ => ∫ s in Ioi (0:ℝ), F s u) =
      (fun u => Real.exp (-r*u) * volterra J V u) := funext hcol
  refine ⟨hc ▸ hpr.integral_prod_right, ?_⟩
  rw [← hc, ← integral_integral_swap hpr, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi hrow


/-- Pointwise error after the fractional convolution is substituted. -/
def residual (J κ : ℝ) (V : ℝ → ℝ) (u : ℝ) :=
  κ / Real.Gamma J * volterra J V u - gap V u

variable {Φ : ℝ → ℝ} {α n : ℕ} {κ : ℝ}

/-- The central error is exactly a Laplace integral of the residual. -/
theorem Layers.error (h : Layers Φ V) (hm : Measurable V)
    (hb : ∀ s, 0 < s → V s ≤ W) (hα : 2 ≤ α)
    (ht : (fun w => Φ w - Real.exp (-w^2/2)) =O[𝓝 0] (fun w : ℝ => |w|^α))
    (hJ : 0 < J) (κ : ℝ) (hn : 0 < n) :
    IntegrableOn (fun u => 2*(n:ℝ)*Real.exp (-(n:ℝ)*u)*residual J κ V u) (Ioi 0) ∧
      (∫ w, centralKernel Φ n w) + κ * (n:ℝ)^(-J) * (∫ w, Φ w ^ n) =
        ∫ u in Ioi (0:ℝ), 2*(n:ℝ)*Real.exp (-(n:ℝ)*u)*residual J κ V u := by
  obtain ⟨h1,h2⟩ := laplace_volterra hJ (Nat.cast_pos.mpr hn) hm h.pos hb
  obtain ⟨hg,he⟩ := h.weighted hα ht hn
  have hst : (fun u => 2*(n:ℝ)*Real.exp (-(n:ℝ)*u)*residual J κ V u) =
      (fun u => 2*(n:ℝ)*κ/Real.Gamma J * (Real.exp (-(n:ℝ)*u) * volterra J V u) -
        2*(n:ℝ)*Real.exp (-(n:ℝ)*u)*gap V u) := by
    funext u
    unfold residual
    ring
  rw [hst]
  refine ⟨(h1.const_mul _).sub hg, ?_⟩
  rw [integral_sub (h1.const_mul _) hg, ← he, integral_const_mul, h2, (h.power hn).2]
  simp_rw [mul_assoc 2 (n:ℝ) (Real.exp _), mul_assoc 2 ((n:ℝ)*Real.exp _) (V _),
    mul_assoc (n:ℝ) (Real.exp _) (V _), integral_const_mul]
  have hG := (Real.Gamma_pos_of_pos hJ).ne'
  field_simp
  ring

private def majorant (J κ r : ℝ) (V : ℝ → ℝ) (u : ℝ) :=
  Real.exp (-r*u) * (κ / Real.Gamma J * volterra J V u + 1)

private lemma majorant_nonneg (hp : ∀ u, 0 < u → 0 < V u) (hJ : 0 < J)
    (hκ : 0 ≤ κ) (r u : ℝ) : 0 ≤ majorant J κ r V u := by
  have := volterra_nonneg hp J u
  unfold majorant
  positivity

private lemma majorant_bound (hm : Measurable V) (hp : ∀ s, 0 < s → 0 < V s)
    (hb : ∀ s, 0 < s → V s ≤ W) (hJ : 0 < J) (hκ : 0 ≤ κ)
    (hk : κ*W ≤ 1) (hr : 0 < r) :
    IntegrableOn (majorant J κ r V) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), majorant J κ r V u) ≤ (r^(-J)+1)/r := by
  obtain ⟨h1,h2⟩ := laplace_volterra hJ hr hm hp hb
  have he := integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0
  have hst : majorant J κ r V =
      (fun u => κ / Real.Gamma J * (Real.exp (-r*u) * volterra J V u) +
        Real.exp (-r*u)) := by
    funext u
    unfold majorant
    ring
  rw [hst]
  refine ⟨(h1.const_mul _).add he, ?_⟩
  rw [integral_add (h1.const_mul _) he, integral_const_mul, h2,
    integral_exp_mul_Ioi (neg_neg_of_pos hr), mul_zero, Real.exp_zero]
  have hG := (Real.Gamma_pos_of_pos hJ).ne'
  calc
    _ ≤ κ / Real.Gamma J * (r^(-J) * Real.Gamma J * (W / r)) + -1 / -r := by
      gcongr
      exact (laplace_bound hm hp hb hr).2
    _ = (κ * W * r^(-J) + 1)/r := by field_simp
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right (add_le_add_left ?_ _) hr.le
      exact mul_le_of_le_one_left (by positivity) hk


private lemma Layers.domination (h : Layers Φ V) {T : ℝ}
    (hJ : 0 < J) (hκ : 0 ≤ κ)
    (he : ∀ u, 0 < u → u ≤ T → gap V u = κ / Real.Gamma J * volterra J V u)
    (hl : ∀ u, T < u → 1 ≤ V u) (hr : 0 < r) {u : ℝ} (hu : 0 < u) :
    |Real.exp (-(2*r)*u) * residual J κ V u| ≤
      Real.exp (-r*T) * majorant J κ r V u := by
  by_cases hx : u ≤ T
  · rw [residual, he u hu hx, sub_self, mul_zero, abs_zero]
    exact mul_nonneg (Real.exp_pos _).le (majorant_nonneg h.pos hJ hκ _ _)
  have hT := not_le.mp hx
  have hV := h.pos u hu
  have hG := h.bound u hu
  have hg : 0 ≤ gap V u := sub_nonneg.mpr (one_div_le_one_div_of_le hV hG)
  have hg' : gap V u ≤ 1 := by
    apply (sub_le_self _ (by positivity : 0 ≤ 1 / √(2*u))).trans
    simpa using one_div_le_one_div_of_le zero_lt_one (hl u hT)
  have hv := volterra_nonneg h.pos J u
  have ha : |residual J κ V u| ≤ κ / Real.Gamma J * volterra J V u + 1 := by
    unfold residual
    rw [abs_le]
    have : 0 ≤ κ / Real.Gamma J * volterra J V u := by positivity
    constructor <;> linarith
  rw [abs_mul, abs_of_pos (Real.exp_pos _), majorant, ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) ha
    (abs_nonneg _) (Real.exp_pos _).le

private lemma exp_tail {σ J : ℝ} (hσ : 1 ≤ σ) (hC : 4*(2^J+1) ≤ σ^3) (hn : 0 < n) :
    4*(2^J+1)*Real.exp (-((n:ℝ)/2)*(56*Real.log σ)) ≤ 1/σ^(25*n) := by
  have hs : 0 < σ := by linarith
  have hpow : Real.exp (-((n:ℝ)/2)*(56*Real.log σ)) = 1/σ^(28*n) := by
    rw [show -((n:ℝ)/2)*(56*Real.log σ) = -(((28*n : ℕ):ℝ)*Real.log σ) by
      push_cast; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs, one_div]
  rw [hpow, ← mul_div_assoc, mul_one, show 28*n = 3*n + 25*n by omega, pow_add]
  have hconst : 4*(2^J+1) ≤ σ^(3*n) :=
    hC.trans (pow_le_pow_right₀ hσ (by omega))
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hconst) (by positivity)

/-- Solving the Volterra equation only through 56 log σ is sufficient.
On the remaining levels the bound uses the transform at half the rate. -/
theorem Layers.cancellation {σ : ℝ} (h : Layers Φ V) (hm : Measurable V)
    (hb : ∀ s, 0 < s → V s ≤ W) (hα : 2 ≤ α)
    (ht : (fun w => Φ w - Real.exp (-w^2/2)) =O[𝓝 0] (fun w : ℝ => |w|^α))
    (hJ : 0 < J) (hκ : 0 ≤ κ) (hk : κ*W ≤ 1)
    (hσ : 1 ≤ σ) (hC : 4*(2^J+1) ≤ σ^3)
    (he : ∀ u, 0 < u → u ≤ 56*Real.log σ → gap V u = κ / Real.Gamma J * volterra J V u)
    (hl : ∀ u, 56*Real.log σ < u → 1 ≤ V u) (hn : 0 < n) :
    |(∫ w, centralKernel Φ n w) + κ * (n:ℝ)^(-J) * (∫ w, Φ w ^ n)| ≤
      1/σ^(25*n) := by
  let r := (n:ℝ)/2
  let T := 56 * Real.log σ
  have hr : 0 < r := by unfold r; positivity
  have hr' : 2*r = (n:ℝ) := by unfold r; ring
  have hrJ : r^(-J) ≤ 2^J := by
    have h1 : (1:ℝ)/2 ≤ r := by
      unfold r
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (neg_nonpos.mpr hJ.le)).trans_eq ?_
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  obtain ⟨hi,heq⟩ := h.error hm hb hα ht hJ κ hn
  obtain ⟨hmj,hmB⟩ := majorant_bound hm h.pos hb hJ hκ hk hr
  rw [heq]
  refine abs_integral_le_integral_abs.trans ?_
  have hmj' := hmj.const_mul (2*(n:ℝ)*Real.exp (-r*T))
  apply (integral_mono_ae hi.abs hmj' ?_).trans
  · rw [integral_const_mul]
    calc
      _ ≤ 2*(n:ℝ)*Real.exp (-r*T) * ((2^J + 1)/r) := by
          apply mul_le_mul_of_nonneg_left (hmB.trans _) (by positivity)
          exact div_le_div_of_nonneg_right (by gcongr) hr.le
      _ = 4*(2^J + 1)*Real.exp (-r*T) := by
          rw [← hr']
          field_simp
          ring
      _ ≤ _ := exp_tail hσ hC hn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hd := h.domination hJ hκ he hl hr hu
    rw [hr'] at hd
    simp only [mul_assoc (2*(n:ℝ)), abs_mul (2*(n:ℝ)), abs_of_nonneg
      (show 0 ≤ 2*(n:ℝ) by positivity)]
    exact mul_le_mul_of_nonneg_left hd (by positivity)

end AbsoluteMoment.Atomic.Central

