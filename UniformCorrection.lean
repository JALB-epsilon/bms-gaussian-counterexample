import ExactObservations
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Uniform estimates in the frequency correction

The estimates of Sections 7 and 9 reduce the construction to a
contraction on a ball. The assumed bounds are stated at each step.

* Any adjacent normalized weights with the specified ratio give
  exponential savings at all real frequencies at once.
* The bandwise error is bounded after summing all levels.
* The direct contraction gives a unique solution on the specified ball
  with norm quadratic in the displacement.
-/

namespace AbsoluteMoment.UniformCorrection

open Filter Set Topology
open scoped NNReal
noncomputable section

/-- For a = A_ℓ(t), b = A_{ℓ+1}(t), x = t/k_ℓ, this is the
exceptional representative estimate in Section 7.3. -/
theorem exceptional_bound {a b L x : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : b ≤ 1)
    (ratio : b = a * Real.exp (L * (x-1))) :
    Real.exp (-L/2) * a * Real.exp (L*x/8) ≤
      Real.exp (-3*L/8) * Real.sqrt a := by
  have hla : Real.log a ≤ 0 := Real.log_nonpos ha.le ha1
  have hsum : Real.log a + L * (x-1) ≤ 0 := by
    apply Real.exp_le_one_iff.mp
    rw [Real.exp_add, Real.exp_log ha, ← ratio]
    exact hb
  calc
    _ = Real.exp (-L/2 + Real.log a + L*x/8) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log ha]
    _ ≤ Real.exp (-3*L/8 + Real.log a/2) := by
      apply Real.exp_le_exp.mpr
      linarith only [hsum, hla]
    _ = _ := by rw [Real.exp_add, Real.exp_half, Real.exp_log ha]

theorem inactive_right {a b L x N : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (hN : 1 ≤ N) (hL : 7900 * Real.log N ≤ L)
    (hx : 3/2 ≤ x) (ratio : b = a * Real.exp (L * (x-1))) :
    a ≤ 1 / N ^ 1900 := by
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hlog := Real.log_nonneg hN
  have hL0 : 0 ≤ L := by linarith
  have h1 : (1900:ℕ) * Real.log N ≤ L * (x-1) := by
    have h := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ x-1 by linarith) hL0
    norm_num
    linarith
  have h2 := Real.exp_le_exp.mpr h1
  rw [Real.exp_nat_mul, Real.exp_log hn] at h2
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h2 ha.le).trans (ratio.symm.le.trans hb)

theorem inactive_left {a b L x N : ℝ} (ha : a ≤ 1)
    (hN : 1 ≤ N) (hL : 7900 * Real.log N ≤ L)
    (hx : x ≤ 3/4) (ratio : b = a * Real.exp (L * (x-1))) :
    b ≤ 1 / N ^ 1900 := by
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hlog := Real.log_nonneg hN
  have hL0 : 0 ≤ L := by linarith
  have h1 : L * (x-1) ≤ -((1900:ℕ) * Real.log N) := by
    have h := mul_le_mul_of_nonneg_left (show x-1 ≤ -(1:ℝ)/4 by linarith) hL0
    norm_num
    linarith
  have h2 := Real.exp_le_exp.mpr h1
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn] at h2
  rw [ratio, one_div]
  exact (mul_le_of_le_one_left (by positivity) ha).trans h2

/-- The terms are the sampling error, the site perturbation, and
the error from the other representatives. B stands for 5^d. -/
def cost (N B : ℝ) : ℝ := 1 / N^100 + N^4 * (1 / N^14 + N^24 / B)

theorem cost_le {N B : ℝ} (hn : 1 ≤ N) (hb : N^2000 ≤ B) :
    cost N B ≤ 3 / N^10 := by
  have hN : 0 < N := by linarith
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hb
  have h1 : 1 / N^100 ≤ 1 / N^10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn (by decide))
  have h2 : N^4 * (1 / N^14) = 1 / N^10 := by field_simp
  have h3 : N^4 * (N^24 / B) ≤ 1 / N^10 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hB (by positivity), one_mul,
        ← pow_add, ← pow_add]
    exact (pow_le_pow_right₀ hn (by decide : 4+24+10 ≤ 2000)).trans hb
  unfold cost
  rw [mul_add, h2]
  exact (add_le_add h1 (add_le_add le_rfl h3)).trans (le_of_eq (by ring))

section Bands

variable {X : Type*} [NormedAddCommGroup X] {ι : Type*}

/-- Resolve the series separately at each weighted band probe (K,y).
No convergence in operator norm of the truncated levels is needed.
The envelope includes the constant and the polynomial band factors. -/
theorem from_band_estimates
    (probe : ι → X → ℂ)
    (hnorm : ∀ (x : X) (b : ℝ), (∀ j, ‖probe j x‖ ≤ b) → ‖x‖ ≤ b)
    (D : X →+ X) {N B C : ℝ} (hn : 1 ≤ N) (hb : N^2000 ≤ B) (hc : 0 ≤ C)
    (M : ι → ℝ) (weight : ι → ℕ → ℝ)
    (hw : ∀ j, HasSum (weight j) (M j)) (hm : ∀ j, M j ≤ C)
    (term : ι → X → ℕ → ℂ)
    (hseries : ∀ j x, HasSum (term j x) (probe j (x - D x)))
    (hterm : ∀ j x l, ‖term j x l‖ ≤ cost N B * weight j l * ‖x‖) :
    ∀ x, ‖x - D x‖ ≤ 3 * C / N^10 * ‖x‖ := by
  have hN : 0 < N := by linarith
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hb
  have hcst : 0 ≤ cost N B := by unfold cost; positivity
  intro x
  apply hnorm
  intro j
  calc
    _ ≤ cost N B * M j * ‖x‖ :=
      (hseries j x).norm_le_of_bounded (((hw j).mul_left _).mul_right _) (hterm j x)
    _ ≤ cost N B * C * ‖x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm j) hcst) (norm_nonneg _)
    _ ≤ 3 / N^10 * C * ‖x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost_le hn hb) hc)
        (norm_nonneg _)
    _ = _ := by ring

end Bands

/-- The right side of the nonlinear Lipschitz estimate and the
linear error sum to at most one half throughout this one ball. -/
theorem lipschitz_budget {N C w a b : ℝ} (hn : 1 ≤ N)
    (hc : 0 ≤ C) (hbig : 12*C ≤ N^2) (hw : w ≤ 1/N^32)
    (ha : a ≤ 1/N^20) (hb : b ≤ 1/N^20) :
    3*C/N^10 + C*N^10*(a+b+w) ≤ 1/2 := by
  have hN : 0 < N := by linarith
  have hw' : w ≤ 1/N^20 :=
    hw.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn (by decide)))
  have hbound := add_le_add (add_le_add ha hb) hw'
  have hbig' : 12*C ≤ N^10 := hbig.trans (pow_le_pow_right₀ hn (by decide))
  calc
    _ ≤ 3*C/N^10 + C*N^10*(1/N^20 + 1/N^20 + 1/N^20) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound (by positivity))
    _ = 6*C/N^10 := by field_simp; ring
    _ ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)]
                  linarith only [hbig']

/-- For |z| ≤ N⁻¹⁶ the constant term fits in half the radius. -/
theorem origin_budget {N C w : ℝ} (hn : 1 ≤ N) (hc : 0 ≤ C)
    (hbig : 12*C ≤ N^2) (hw : w ≤ 1/N^32) :
    2 * (C*N^10*w) ≤ 1/N^20 := by
  have hN : 0 < N := by linarith
  calc
    _ ≤ 2 * (C*N^10*(1/N^32)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) (by norm_num)
    _ = (2*C/N^2) * (1/N^20) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem disk_budget {N : ℝ} (z : ℂ) (hz : ‖z‖ ≤ 1/N^16) :
    ‖z‖^2 ≤ 1/N^32 := by
  calc
    _ ≤ (1/N^16)^2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    _ = _ := by rw [div_pow, one_pow, ← pow_mul]

section Inversion

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

theorem solve_closed_ball (F : X → X) {r b : ℝ}
    (hr : 0 ≤ r) (hb : 2*b ≤ r) (h0 : ‖F 0‖ ≤ b)
    (hcontract : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ (1/2:ℝ) * ‖x-y‖) :
    ∃ u : X, F u = u ∧ ‖u‖ ≤ r ∧ ‖u‖ ≤ 2*b ∧
      Tendsto (fun n : ℕ => F^[n] 0) atTop (𝓝 u) ∧
      (∀ n : ℕ, ‖u - F^[n] 0‖ ≤ r*(1/2:ℝ)^n) ∧
      (∀ v : X, ‖v‖ ≤ r → F v = v → v = u) := by
  let S := Metric.closedBall (0:X) r
  have hmem (x : X) : x ∈ S ↔ ‖x‖ ≤ r := by simp [S, Metric.mem_closedBall]
  have hbound {x : X} (hx : ‖x‖ ≤ r) : ‖F x‖ ≤ (1/2:ℝ)*‖x‖ + b := by
    have h := hcontract x 0 hx (by simpa using hr)
    rw [sub_zero] at h
    exact (norm_le_norm_sub_add (F x) (F 0)).trans (add_le_add h h0)
  have hmap : MapsTo F S S := by
    intro x hx
    rw [hmem] at hx ⊢
    linarith only [hbound hx, hx, hb]
  have hc : ContractingWith (1/2:ℝ≥0) (hmap.restrict F S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x.val) (F y.val) ≤ (↑(1/2:ℝ≥0) : ℝ) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    exact hcontract _ _ ((hmem _).mp x.property) ((hmem _).mp y.property)
  have hcomp : IsComplete S := Metric.isClosed_closedBall.isComplete
  have hz : (0:X) ∈ S := Metric.mem_closedBall_self hr
  obtain ⟨u, hu, heq, hiter, _⟩ :=
    ContractingWith.exists_fixedPoint' hcomp hmap hc hz (edist_ne_top _ _)
  have hnorm := (hmem u).mp hu
  change F u = u at heq
  refine ⟨u, heq, hnorm, ?_, hiter, ?_, ?_⟩
  · have h := hbound hnorm
    rw [heq] at h
    linarith only [h]
  · intro n
    have hin (m : ℕ) : F^[m] 0 ∈ S := (hmap.iterate m) hz
    induction n with
    | zero => simpa using hnorm
    | succ k ih =>
      have hstep := hcontract u (F^[k] 0) hnorm ((hmem _).mp (hin k))
      rw [heq] at hstep
      rw [Function.iterate_succ_apply']
      calc
        _ ≤ _ := hstep
        _ ≤ (1/2:ℝ) * (r*(1/2:ℝ)^k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  · intro v hv hfv
    have h := hcontract v u hv hnorm
    rw [hfv, heq] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith only [h]) (norm_nonneg _)))

end Inversion

section Correction

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

/-- The quantitative alternative to the implicit-function step, from
the estimates of Section 9.3. E is evaluated at a fixed z, which
can be any member of the common disk. -/
theorem correction {N C : ℝ} (hn : 1 ≤ N) (hc : 0 ≤ C) (hbig : 12*C ≤ N^2)
    (D : X →+ X) (z : ℂ) (hz : ‖z‖ ≤ 1/N^16) (E : X → X)
    (hD : ∀ x, ‖x - D x‖ ≤ 3*C/N^10 * ‖x‖)
    (h0 : ‖E 0‖ ≤ C*N^10*‖z‖^2)
    (hE : ∀ x y, ‖x‖ ≤ 1/N^20 → ‖y‖ ≤ 1/N^20 →
      ‖E x - E y‖ ≤ C*N^10*(‖x‖+‖y‖+‖z‖^2) * ‖x-y‖) :
    ∃ u : X, D u + E u = 0 ∧ ‖u‖ ≤ 1/N^20 ∧ ‖u‖ ≤ 2*(C*N^10*‖z‖^2) ∧
      Tendsto (fun n : ℕ => (fun x => x - (D x + E x))^[n] 0) atTop (𝓝 u) ∧
      (∀ n : ℕ, ‖u - (fun x => x - (D x + E x))^[n] 0‖ ≤ (1/N^20)*(1/2:ℝ)^n) ∧
      (∀ v : X, ‖v‖ ≤ 1/N^20 → D v + E v = 0 → v = u) := by
  have hN : 0 < N := by linarith
  let F := fun x => x - (D x + E x)
  have hF0 : ‖F 0‖ ≤ C*N^10*‖z‖^2 := by simpa [F] using h0
  have hctr (x y : X) (hx : ‖x‖ ≤ 1/N^20) (hy : ‖y‖ ≤ 1/N^20) :
      ‖F x - F y‖ ≤ (1/2:ℝ) * ‖x-y‖ := by
    have he : F x - F y = ((x-y) - D (x-y)) - (E x - E y) := by
      dsimp [F]
      rw [map_sub]
      abel
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add (hD (x-y)) (hE x y hx hy)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (lipschitz_budget hn hc hbig (disk_budget z hz) hx hy) (norm_nonneg _)
  obtain ⟨u,hfu,hu,hb,ht,hrate,huq⟩ :=
    solve_closed_ball F (by positivity : 0 ≤ 1/N^20)
      (origin_budget hn hc hbig (disk_budget z hz)) hF0 hctr
  have hs (x : X) : F x = x ↔ D x + E x = 0 := by
    simp [F]
  refine ⟨u, (hs u).mp hfu, hu, hb, ht, hrate, ?_⟩
  intro v hv h
  exact huq v hv ((hs v).mpr h)

/-- Single implication from band sums and the nonlinear estimates.
The constant and the ball are common to all z in the disk. -/
theorem correction_from_bands {ι : Type*}
    (probe : ι → X → ℂ)
    (hnorm : ∀ (x : X) (b : ℝ), (∀ j, ‖probe j x‖ ≤ b) → ‖x‖ ≤ b)
    (D : X →+ X) {N B C : ℝ} (hn : 1 ≤ N) (hb : N^2000 ≤ B)
    (hc : 0 ≤ C) (hbig : 12*C ≤ N^2)
    (M : ι → ℝ) (weight : ι → ℕ → ℝ)
    (hw : ∀ j, HasSum (weight j) (M j)) (hm : ∀ j, M j ≤ C)
    (term : ι → X → ℕ → ℂ)
    (hseries : ∀ j x, HasSum (term j x) (probe j (x - D x)))
    (hterm : ∀ j x l, ‖term j x l‖ ≤ cost N B * weight j l * ‖x‖)
    (E : ℂ → X → X)
    (h0 : ∀ z : ℂ, ‖z‖ ≤ 1/N^16 → ‖E z 0‖ ≤ C*N^10*‖z‖^2)
    (hE : ∀ z : ℂ, ‖z‖ ≤ 1/N^16 → ∀ x y, ‖x‖ ≤ 1/N^20 → ‖y‖ ≤ 1/N^20 →
      ‖E z x - E z y‖ ≤ C*N^10*(‖x‖+‖y‖+‖z‖^2) * ‖x-y‖) :
    ∀ z : ℂ, ‖z‖ ≤ 1/N^16 →
    ∃ u : X, D u + E z u = 0 ∧ ‖u‖ ≤ 1/N^20 ∧ ‖u‖ ≤ 2*(C*N^10*‖z‖^2) ∧
      Tendsto (fun n : ℕ => (fun x => x - (D x + E z x))^[n] 0) atTop (𝓝 u) ∧
      (∀ n : ℕ, ‖u - (fun x => x - (D x + E z x))^[n] 0‖ ≤ (1/N^20)*(1/2:ℝ)^n) ∧
      (∀ v : X, ‖v‖ ≤ 1/N^20 → D v + E z v = 0 → v = u) := by
  have hD := from_band_estimates probe hnorm D hn hb hc M weight hw hm term hseries hterm
  intro z hz
  exact correction hn hc hbig D z hz (E z) hD (h0 z hz) (hE z hz)

end Correction

#print axioms exceptional_bound
#print axioms inactive_right
#print axioms inactive_left
#print axioms correction_from_bands

/-- Analyticity of each sample of the correction, if every iterate
has analytic samples. The uniform error estimate in correction_from_bands
supplies hrate. This proof works directly with scalar samples. -/
theorem analytic_sample {X : Type*} [NormedAddCommGroup X]
    (F : ℂ → X → X) (u : ℂ → X) (P : X → ℂ) (hP : UniformContinuous P)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (r : ℝ)
    (hrate : ∀ z ∈ Ω, ∀ n : ℕ, ‖u z - (F z)^[n] 0‖ ≤ r*(1/2:ℝ)^n)
    (hiter : ∀ n : ℕ, DifferentiableOn ℂ (fun z => P ((F z)^[n] 0)) Ω) :
    AnalyticOnNhd ℂ (fun z => P (u z)) Ω := by
  have hpow : Tendsto (fun n : ℕ => r*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r
  have hlim : TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) => (F z)^[n] 0) u atTop Ω := by
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn
    intro z hz
    rw [dist_eq_norm]
    exact (hrate z hz n).trans_lt hn
  have hconv := (hP.comp_tendstoUniformlyOn hlim).tendstoLocallyUniformlyOn
  exact (hconv.differentiableOn (Eventually.of_forall hiter) hΩ).analyticOnNhd hΩ

#print axioms analytic_sample

end
end AbsoluteMoment.UniformCorrection

