import NineBudget

/-!
# Normal convergence in the real frequency

The absolute value of a site's exponential is monotone in the real
frequency. The two endpoints of a compact interval therefore provide
a common summable majorant. The resulting estimates justify the real
frequency sums and their rearrangement by residue class.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open AtomicMellin (Sites Units₅ step step_pos padicZ reflect rho)
open ContinuousMellin (Site Samples)
open Metric
open scoped AtomicMellin
open AtomicMellin (siteWeight displacement base_five_bound padicZ_lower_bound)
open ContinuousMellin (attenuation offset cellWeight relError s twist Q siteSymbol frequencySum)


/-- Continuous terms with a summable bound on every compact interval. -/
structure Normal {ι : Type*} (F : ι → Profile) : Prop where
  cont : ∀ i, Continuous (F i)
  majorant : ∀ a b : ℝ, ∃ d : ι → ℝ, Summable d ∧ ∀ i ξ, ξ ∈ Icc a b → ‖F i ξ‖ ≤ d i

def total {ι : Type*} (F : ι → Profile) (ξ : ℝ) := ∑' i, F i ξ

namespace Normal
variable {ι : Type*} {F G : ι → Profile}

theorem summable (h : Normal F) (ξ : ℝ) : Summable (fun i => F i ξ) := by
  obtain ⟨_,hd,hb⟩ := h.majorant ξ ξ
  exact Summable.of_norm_bounded hd (fun i => hb i _ ⟨le_rfl,le_rfl⟩)

theorem continuous (h : Normal F) : Continuous (total F) := by
  apply continuous_iff_continuousAt.2
  intro ξ
  obtain ⟨d,hd,hb⟩ := h.majorant (ξ-1) (ξ+1)
  exact (continuousOn_tsum (fun i => (h.cont i).continuousOn) hd hb).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

theorem sub (h : Normal F) (h' : Normal G) : Normal (F-G) := by
  refine ⟨fun i => (h.cont i).sub (h'.cont i),fun a b => ?_⟩
  obtain ⟨_,hd,hb⟩ := h.majorant a b
  obtain ⟨_,he,hc⟩ := h'.majorant a b
  exact ⟨_,hd.add he,fun i ξ hx =>
    (norm_sub_le _ _).trans (add_le_add (hb i ξ hx) (hc i ξ hx))⟩

theorem total_sub (h : Normal F) (h' : Normal G) : total (F-G) = total F - total G :=
  funext (fun ξ => (h.summable ξ).tsum_sub (h'.summable ξ))

theorem restrict (h : Normal F) (p : ι → Prop) [DecidablePred p] :
    Normal (fun i => if p i then F i else 0) := by
  refine ⟨fun i => ?_,fun a b => ?_⟩
  · split
    · exact h.cont i
    · exact continuous_zero
  · obtain ⟨_,hd,hb⟩ := h.majorant a b
    refine ⟨_,hd,fun i ξ hx => ?_⟩
    split
    · exact hb i ξ hx
    · simpa using (norm_nonneg _).trans (hb i ξ hx)

end Normal

theorem s_ne {J : ℝ} (hJ : 0 < J) (ξ : ℝ) : s J (step 5 J) ξ ≠ 0 := by
  have hs : (s J (step 5 J) ξ).re = -(J * step 5 J) := by simp [s]
  intro h
  rw [h, Complex.zero_re] at hs
  exact (neg_lt_zero.mpr (mul_pos hJ
    (step_pos (by decide : (1:ℤ)<5) hJ))).ne hs.symm

theorem cont_s (J : ℝ) : Continuous (s J (step 5 J)) := by
  unfold s
  fun_prop

theorem cont_twist (y : ℝ) : Continuous (fun ξ => twist ξ y) := by
  unfold twist
  fun_prop

theorem cont_base (η : Measure Units₅) (J : ℝ) (m : Site) :
    Continuous (fun ξ => baseSymbol η J ξ m) :=
  (((cont_s J).mul_const _).cexp).const_mul _

/-- The real exponential increases or decreases throughout the interval. -/
theorem base_interval (η : Measure Units₅) (J : ℝ) (m : Site) {a b ξ : ℝ}
    (hx : ξ ∈ Icc a b) :
    ‖baseSymbol η J ξ m‖ ≤ ‖baseSymbol η J a m‖ + ‖baseSymbol η J b m‖ := by
  let h := displacement (padicZ η J) J m
  have hs (t : ℝ) : (s J (step 5 J) t * h).re =
      -(J * step 5 J) * h.re - (2*π*t) * h.im := by simp [s]
  unfold baseSymbol
  simp only [norm_mul, Complex.norm_exp, ←mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change Real.exp ((s J (step 5 J) ξ * h).re) ≤ _
  change _ ≤ Real.exp ((s J (step 5 J) a * h).re) + Real.exp ((s J (step 5 J) b * h).re)
  simp only [hs]
  rcases le_total 0 h.im with hh | hh
  · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    apply Real.exp_le_exp.2
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 (by positivity)) hh) _
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    apply Real.exp_le_exp.2
    exact sub_le_sub_left
      (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hx.2 (by positivity)) hh) _

theorem compact_bound {f : Profile} (hf : Continuous f) (a b : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ ∈ Icc a b, ‖f ξ‖ ≤ D := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max 0 D,le_max_left _ _,fun ξ hx => (hD ξ hx).trans (le_max_right _ _)⟩

namespace System
variable (S : System)

def series (f : (ℤ × Site) → Profile) (i : ℤ × Site) (ξ : ℝ) :=
  S.weight ξ i * f i ξ

theorem cont_prefactor (hB : Continuous S.B) :
    Continuous (fun ξ => twist ξ S.U / (S.B ξ : ℂ)) :=
  (cont_twist _).div (Complex.continuous_ofReal.comp hB)
    (fun ξ => Complex.ofReal_ne_zero.2 (S.nz ξ))

theorem normal (hB : Continuous S.B) (f : (ℤ × Site) → Profile)
    (hc : ∀ i, Continuous (f i))
    (hb : ∀ a b : ℝ, ∃ d : ℤ → ℝ, (∀ g, 0 ≤ d g) ∧ Summable d ∧
      ∀ i ξ, ξ ∈ Icc a b → ‖f i ξ‖ ≤ d i.1) :
    Normal (S.series f) := by
  refine ⟨fun i => ((cont_twist _).mul
    ((S.cont_prefactor hB).mul (cont_base S.η S.J i.2))).mul (hc i),fun a b => ?_⟩
  obtain ⟨d,hd,hs,hf⟩ := hb a b
  obtain ⟨M,hM,hu⟩ := compact_bound (S.cont_prefactor hB) a b
  have he := ((base_summable S.η S.pos a).add (base_summable S.η S.pos b)).mul_left M
  refine ⟨_,hs.mul_of_nonneg he hd
    (fun m => mul_nonneg hM (add_nonneg (norm_nonneg _) (norm_nonneg _))),?_⟩
  intro i ξ hx
  simp only [series,weight,SectionSeven.outside,norm_mul,ContinuousMellin.twist_norm,
    one_mul]
  rw [mul_comm _ ‖f i ξ‖]
  exact mul_le_mul (hf i ξ hx)
    (mul_le_mul (hu ξ hx) (base_interval S.η S.J _ hx) (norm_nonneg _) hM)
    (by positivity) (hd _)


def linearPart (u : Profile) (i : ℤ × Site) (_ : ℝ) := S.scheme.lift u i.1 i.2

def bracket (s e d : ℂ) := ((1+e)*Complex.exp (s*d)-1)/s

def remainder (s e d d' : ℂ) := bracket s e d - bracket s e d' - (d-d')

def equationPart (z : ℂ) (u : Profile) (i : ℤ × Site) (ξ : ℝ) :=
  bracket (s S.J (step 5 S.J) ξ) (relError z i.1 i.2) (S.scheme.lift u i.1 i.2)

def higherPart (z : ℂ) (u v : Profile) (i : ℤ × Site) (ξ : ℝ) :=
  remainder (s S.J (step 5 S.J) ξ) (relError z i.1 i.2)
    (S.scheme.lift u i.1 i.2) (S.scheme.lift v i.1 i.2)

variable {S} {u v : Profile} {D E : ℝ} {z : ℂ}

theorem normal_linear (hB : Continuous S.B) (hu : Bound S.ψ u D) :
    Normal (S.series (S.linearPart u)) := by
  apply S.normal hB _ (fun _ => continuous_const)
  intro a b
  refine ⟨_,fun g => mul_nonneg (mul_nonneg S.estimates.nonneg hu.nonneg)
    (decay_pos _).le,decay_summable.mul_left (S.L*D),?_⟩
  intro i ξ hx
  simpa only [linearPart,decay,mul_one_div] using S.estimates.global hu i.1 i.2

theorem normal_equation (hB : Continuous S.B) (hu : Bound S.ψ u D) (hz : ‖z‖ ≤ 1/4) :
    Normal (S.series (S.equationPart z u)) := by
  apply S.normal hB
  · intro i
    exact (((((cont_s S.J).mul_const _).cexp.const_mul _).sub continuous_const).div
      (cont_s S.J) (s_ne S.pos))
  intro a b
  obtain ⟨M,hM,hM'⟩ := compact_bound (cont_s S.J) a b
  obtain ⟨N,hN,hN'⟩ := compact_bound ((cont_s S.J).inv₀ (s_ne S.pos)) a b
  have hp := mul_nonneg S.estimates.nonneg hu.nonneg
  have h0 := mul_nonneg hM hp
  refine ⟨_,?_,(scale_summable (M * (S.L*D))).mul_right N,?_⟩
  · intro g
    exact mul_nonneg (add_nonneg (mul_nonneg
      (mul_nonneg (by positivity) h0) (decay_pos _).le) (by positivity)) hN
  intro i ξ hx
  unfold equationPart bracket
  rw [div_eq_mul_inv,norm_mul]
  refine mul_le_mul (increment_bound h0 hz _ _ ?_) (hN' ξ hx) (norm_nonneg _) ?_
  · rw [norm_mul,mul_assoc M,decay,mul_one_div]
    exact mul_le_mul (hM' ξ hx) (S.estimates.global hu _ _) (norm_nonneg _) hM
  · exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) h0) (decay_pos _).le)
      (by positivity)

/-- The normalized double sum equals the equation using the original
order of summation. -/
theorem total_equation (hB : Continuous S.B) (hu : Bound S.ψ u D) (hz : ‖z‖ ≤ 1/4) :
    total (S.series (S.equationPart z u)) = S.equation z u := by
  funext ξ
  rw [total, (normal_equation hB hu hz |>.summable ξ).tsum_prod]
  unfold equation Q frequencySum
  rw [←tsum_mul_left]
  apply tsum_congr
  intro g
  rw [←tsum_mul_left,←tsum_mul_left]
  apply tsum_congr
  intro m
  unfold series weight SectionSeven.outside SectionSeven.baseSymbol baseSymbol
    equationPart bracket siteSymbol
  dsimp only
  ring

theorem series_higher (S : System) (z : ℂ) (hu : Continuous u) (hv : Continuous v) :
    S.series (S.higherPart z u v) =
      S.series (S.equationPart z u) - S.series (S.equationPart z v) -
      S.series (S.linearPart (u-v)) := by
  funext i ξ
  simp only [series,equationPart,linearPart,higherPart,remainder,
    S.scheme.lift_sub hu hv, Pi.sub_apply,mul_sub]

theorem normal_higher (hB : Continuous S.B) (hu : Bound S.ψ u D)
    (hv : Bound S.ψ v E) (hz : ‖z‖ ≤ 1/4) :
    Normal (S.series (S.higherPart z u v)) := by
  rw [S.series_higher z hu.cont hv.cont]
  exact ((normal_equation hB hu hz).sub (normal_equation hB hv hz)).sub
    (normal_linear hB (hu.sub S.bands hv))

theorem total_higher (hB : Continuous S.B) (hu : Bound S.ψ u D)
    (hv : Bound S.ψ v E) (hz : ‖z‖ ≤ 1/4) :
    total (S.series (S.higherPart z u v)) = S.residual z u v := by
  rw [S.series_higher z hu.cont hv.cont,
    ((normal_equation hB hu hz).sub (normal_equation hB hv hz)).total_sub
      (normal_linear hB (hu.sub S.bands hv)),
    (normal_equation hB hu hz).total_sub (normal_equation hB hv hz),
    total_equation hB hu hz, total_equation hB hv hz]
  rfl

end System

#print axioms System.total_equation
#print axioms System.total_higher
end
end SectionNine
