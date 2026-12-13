import CentralConclusion

/-!
# Uniform local estimate in Lemma 2.2

One constant bounds the Gaussian remainder on the whole unit interval
for every sufficiently large scale. The witness also satisfies all the
other estimates of the central lemma.
-/

open Filter AbsoluteMoment.Atomic.Central AbsoluteMoment.Atomic.Construction
noncomputable section
namespace CentralProfile

theorem uniform_germ {j : ℕ} (hj : 1 ≤ j) (cD : ℝ) (hcD : 0 < cD) :
    ∃ c C M : ℝ, 0 < c ∧ 0 < C ∧ 0 < M ∧ ∀ᶠ σ : ℝ in atTop, ∃ Φ,
      CentralEstimates j cD c C σ Φ ∧
      ∀ w : ℝ, |w| ≤ 1 → |Φ w - Real.exp (-w^2/2)| ≤ M * |w|^(alpha j) := by
  obtain ⟨D,R,h,_⟩ := central_equation hj
  obtain ⟨c,C,hc,hC,he⟩ := branch_estimates h hcD
  obtain ⟨E,hE,hf⟩ := factor_uniform h hcD 0
  have hp := coupling_pos j
  refine ⟨c,C,coupling j*E,hc,hC,mul_pos hp hE,?_⟩
  filter_upwards [he,hf,eventual_data h hcD,eventual_kappa_small j hcD zero_lt_one]
    with σ hσ hg hd hκ
  refine ⟨_,hσ,?_⟩
  intro w hw
  have hT := hd.1.Tpos
  have hcut : stretch cutoff (width (height σ)) w = 1 := by
    apply cutoff_one
    rw [div_pow,width_sq hT,div_le_iff₀ (by positivity)]
    have hh := pow_le_pow_left₀ (abs_nonneg w) hw 2
    rw [sq_abs] at hh
    linarith [hd.1.large]
  have hshape := hd.1.decomposition w
  rw [scale_coupling] at hshape
  change center j D cD σ w = terms 0 (stretch cutoff (width (height σ))) w -
    kappa j cD σ * coupling j * terms (alpha j) (factor j D cD σ) |w| at hshape
  have hb : |factor j D cD σ (|w|)| ≤ E := by
    simpa only [iteratedDeriv_zero] using hg.bound 0 le_rfl |w|
  have hk := hd.1.pos
  have hg1 : gauss w = Real.exp (-w^2/2) := by unfold gauss; congr 1; ring
  have hg2 : |gauss (|w|)| ≤ 1 := by
    rw [gauss,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    nlinarith [sq_nonneg |w|]
  rw [hshape,terms,terms,hcut,pow_zero,one_mul,mul_one,←hg1,sub_right_comm,sub_self,
      zero_sub,abs_neg,abs_mul,abs_of_pos (mul_pos hk hp),abs_mul,abs_mul,abs_pow,abs_abs]
  calc
    _ ≤ 1 * coupling j * (|w| ^ alpha j * 1 * E) := by gcongr
    _ = _ := by ring

#print axioms CentralProfile.uniform_germ
end CentralProfile
