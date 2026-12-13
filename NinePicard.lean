import NineBands

/-!
# Uniform iteration in the weighted band norm

All estimates are inequalities on continuous functions, so the limit
does not require a choice of representatives in any quotient space.
The rate bound is uniform on the whole parameter disk.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section

abbrev Operator := Profile → Profile

def iterate (F : Operator) (n : ℕ) := F^[n] 0

@[simp] theorem iterate_zero (F : Operator) : iterate F 0 = 0 := rfl
theorem iterate_succ (F : Operator) (n : ℕ) :
    iterate F (n+1) = F (iterate F n) := Function.iterate_succ_apply' _ _ _

structure Contraction (ψ : Family) (F : Operator) (R a : ℝ) : Prop where
  small : 2*a ≤ R
  start : Bound ψ (F 0) a
  step : ∀ {u v : Profile} {D : ℝ}, Bound ψ u R → Bound ψ v R → Bound ψ (u-v) D →
    Bound ψ (F u-F v) (D/2)

structure Solution (ψ : Family) (F : Operator) (R a : ℝ) (u : Profile) : Prop where
  fixed : F u = u
  bound : Bound ψ u R
  quadratic : Bound ψ u (2*a)
  rate : ∀ n, Bound ψ (iterate F n - u) (R*(1/2)^n)
  tendsto : ∀ x, Tendsto (fun n => iterate F n x) atTop (𝓝 (u x))
  unique : ∀ v, Bound ψ v R → F v = v → v = u

variable {ψ : Family} {F : Operator} {R a C : ℝ}

theorem Contraction.nonneg (h : Contraction ψ F R a) : 0 ≤ R :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.start.nonneg).trans h.small

theorem Contraction.iterate_quadratic (h : Contraction ψ F R a) (hp : Bands ψ C) (n : ℕ) :
    Bound ψ (iterate F n) (2*a) := by
  induction n with
  | zero => exact Bound.zero _ (mul_nonneg (by norm_num) h.start.nonneg)
  | succ n ih =>
    have hi := h.step (ih.mono h.small) (Bound.zero ψ h.nonneg) (D:=2*a) (by simpa using ih)
    rw [iterate_succ]
    simpa only [sub_add_cancel,show 2*a/2+a=2*a by ring] using hi.add hp h.start

theorem Contraction.in_ball (h : Contraction ψ F R a) (hp : Bands ψ C) (n : ℕ) :
    Bound ψ (iterate F n) R := (h.iterate_quadratic hp n).mono h.small

theorem Contraction.tail (h : Contraction ψ F R a) (hp : Bands ψ C) (k l : ℕ) :
    Bound ψ (iterate F k - iterate F (k+l)) (R*(1/2)^k) := by
  induction k with
  | zero =>
    simpa using (h.in_ball hp l).neg
  | succ k ih =>
    rw [Nat.succ_add,iterate_succ,iterate_succ]
    exact (h.step (h.in_ball hp _) (h.in_ball hp _) ih).mono
      (by rw [pow_succ];exact le_of_eq (by ring))

theorem geometric_limit (c : ℝ) : Tendsto (fun n : ℕ => c*(1/2:ℝ)^n) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := c)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num))

theorem Contraction.solve (h : Contraction ψ F R a) (hp : Bands ψ C) :
    ∃ u, Solution ψ F R a u := by
  have hc (x : ℝ) : CauchySeq (fun k => iterate F k x) :=
    cauchySeq_of_le_geometric (1/2) (evalConstant * R) (by norm_num) (fun k => by
      simpa only [dist_eq_norm, Pi.sub_apply,mul_assoc] using (h.tail hp k 1).eval hp x)
  choose u hu using fun x => cauchySeq_tendsto_of_complete (hc x)
  have shift (k : ℕ) : Tendsto (fun l : ℕ => k+l) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat k
  have hrate (k : ℕ) (x : ℝ) :
      dist (u x) (iterate F k x) ≤ evalConstant * R * (1/2)^k := by
    rw [dist_comm,dist_eq_norm,mul_assoc]
    exact le_of_tendsto ((tendsto_const_nhds (x:=iterate F k x)).sub
      ((hu x).comp (shift k))).norm (Eventually.of_forall (fun l => (h.tail hp k l).eval hp x))
  have ht : TendstoUniformly (iterate F) u atTop := by
    refine Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)
    filter_upwards [(geometric_limit (evalConstant*R)).eventually (gt_mem_nhds hε)] with k hk
    exact fun x => (hrate k x).trans_lt hk
  have hcont : Continuous u :=
    ht.continuous (Frequently.of_forall (fun k => (h.in_ball hp k).cont))
  have hb := Bound.limit hp (h.in_ball hp) hcont hu
  have hq := Bound.limit hp (h.iterate_quadratic hp) hcont hu
  have hr (k : ℕ) : Bound ψ (iterate F k - u) (R*(1/2)^k) := by
    apply Bound.limit hp (h.tail hp k) ((h.in_ball hp k).cont.sub hcont)
    intro x
    exact (tendsto_const_nhds (x := iterate F k x)).sub ((hu x).comp (shift k))
  refine ⟨u,?_,hb,hq,hr,hu,?_⟩
  · funext x
    have ht' := ((hu x).comp (tendsto_add_atTop_nat 1)).sub
      (tendsto_const_nhds (x := F u x))
    have hg := geometric_limit (evalConstant*R/2)
    have hi := le_of_tendsto_of_tendsto' ht'.norm hg (fun k => by
      have hd := (h.step (h.in_ball hp k) hb (hr k)).eval hp x
      simpa only [Function.comp_apply, iterate_succ,Pi.sub_apply,
        show evalConstant*R/2 * (1/2)^k = evalConstant * (R*(1/2)^k/2) by ring] using hd)
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hi)).symm
  · intro v hv he
    have hdist (k : ℕ) : Bound ψ (iterate F k - v) (R*(1/2)^k) := by
      induction k with
      | zero => simpa using hv.neg
      | succ k ih =>
        have hd := h.step (h.in_ball hp k) hv ih
        rw [he] at hd
        rw [iterate_succ]
        exact hd.mono (le_of_eq (by rw [pow_succ];ring))
    funext x
    have hh := le_of_tendsto_of_tendsto' ((hu x).sub (tendsto_const_nhds (x:=v x))).norm
      (geometric_limit (evalConstant*R)) (fun k => by
        simpa only [mul_assoc,Pi.sub_apply] using (hdist k).eval hp x)
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hh)).symm


theorem differentiable_limit {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    {v : ℕ → ℂ → ℂ} (h : ∀ n, DifferentiableOn ℂ (v n) Ω) (D : ℝ)
    (he : ∀ z ∈ Ω, ∀ n, ‖u z - v n z‖ ≤ D*(1/2)^n) :
    DifferentiableOn ℂ u Ω := by
  have ht : TendstoUniformlyOn v u atTop Ω := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
    filter_upwards [(geometric_limit D).eventually (gt_mem_nhds hε)] with k hk
    intro z hz
    rw [dist_eq_norm]
    exact (he _ hz k).trans_lt hk
  exact ht.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall h) hΩ

/-- Holomorphic dependence only at individual frequencies is needed. -/
def Holomorphic (Ω : Set ℂ) (u : ℂ → Profile) :=
  ∀ ξ, DifferentiableOn ℂ (fun z => u z ξ) Ω

theorem holomorphic_limit {Ω : Set ℂ} (hΩ : IsOpen Ω) (hp : Bands ψ C)
    {F : ℂ → Operator} {b : ℂ → ℝ} {u : ℂ → Profile}
    (hs : ∀ z ∈ Ω, Solution ψ (F z) R (b z) (u z))
    (hi : ∀ n, Holomorphic Ω (fun z => iterate (F z) n)) :
    Holomorphic Ω u := by
  intro ξ
  refine differentiable_limit hΩ (v:=fun n z => iterate (F z) n ξ)
    (fun n => hi n ξ) (evalConstant*R) ?_
  intro z hz n
  simpa only [Pi.sub_apply,norm_sub_rev,mul_assoc] using ((hs z hz).rate n).eval hp ξ

#print axioms Contraction.solve
#print axioms holomorphic_limit

end
end SectionNine

