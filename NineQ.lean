import NineSamples

/-!
# Analyticity and symmetry of the continuous Mellin equation

At each fixed frequency the series is normally convergent on the parameter
disk. The majorant separates the inverse-square site weight from the
summable bound in the scale variable.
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


variable {η : Measure Units₅} {J U : ℝ} {B : ℝ → ℝ}
  {z : ℂ} {d : Samples} {Ω : Set ℂ}

theorem error_even (z : ℂ) (g : ℤ) (m : Site) : relError (-z) g m = relError z g m := by
  unfold relError cellWeight offset
  simp only [mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  rw [add_comm (1 / _)]

theorem Q_even (η : Measure Units₅) (J U : ℝ) (B : ℝ → ℝ) (z : ℂ) (d : Samples) :
    Q η J U B (-z) d = Q η J U B z d := by
  funext ξ
  simp only [Q,frequencySum,siteSymbol,error_even]

theorem error_reflect (z : ℝ) (g : ℤ) (m : Site) :
    relError z g (reflect 5 m) = conj (relError z g m) := by
  unfold relError cellWeight offset
  change ((-m.val:ℤ):ℂ)^2 * _ - 1 = _
  simp only [reflect,Equiv.coe_fn_mk,Int.cast_neg,neg_sq,map_sub,map_mul,map_div₀,map_add,
    map_pow,map_one,map_ofNat,map_intCast,Complex.conj_ofReal]
  rw [show -(m.val:ℂ)+(attenuation g:ℂ)*z = -((m.val:ℂ)-(attenuation g:ℂ)*z) by ring,
    show -(m.val:ℂ)-(attenuation g:ℂ)*z = -((m.val:ℂ)+(attenuation g:ℂ)*z) by ring,
    neg_sq,neg_sq,add_comm (1 / _)]

theorem s_reflect (J p ξ : ℝ) : s J p (-ξ) = conj (s J p ξ) := by
  simp [s,map_ofNat]

theorem twist_reflect (ξ x : ℝ) : twist (-ξ) x = conj (twist ξ x) := by
  rw [twist,twist,← Complex.exp_conj]
  rw [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg]
  simp only [mul_neg,neg_mul]

theorem site_reflect (η : Measure Units₅) [IsProbabilityMeasure η]
    (hJ : 0 < J) (z : ℝ) (hd : Paired d) (ξ : ℝ) (g : ℤ) (m : Site) :
    siteSymbol η J z d (-ξ) g (reflect 5 m) = conj (siteSymbol η J z d ξ g m) := by
  have hw : siteWeight (reflect 5 m) = conj (siteWeight m) := by
    simp [siteWeight,reflect]
  have hm := AtomicMellin.displacement_reflect (b:=5) (by decide) hJ
    (fun m => base_five_bound.trans_le (padicZ_lower_bound η hJ m))
    (AtomicMellin.padicZ_reflect η J) m
  simp only [siteSymbol,hw,s_reflect,hm,error_reflect, hd g m,map_mul,
    map_sub,map_add,map_one,← Complex.exp_conj]

theorem Q_hermitian (η : Measure Units₅) [IsProbabilityMeasure η] (U : ℝ)
    (hJ : 0 < J) (z : ℝ) (hd : Paired d) (hB : ∀ ξ, B (-ξ) = B ξ) :
    Hermitian (Q η J U B z d) := by
  intro ξ
  unfold Q frequencySum
  simp only [Complex.conj_tsum,map_mul,map_div₀,twist_reflect,s_reflect,hB,Complex.conj_ofReal]
  congr 1
  apply tsum_congr
  intro g
  rw [←(reflect 5).tsum_eq (fun m => siteSymbol η J z d (-ξ) g m)]
  simp only [site_reflect η hJ z hd]

theorem offset_small (hz : ‖z‖ ≤ 1/4) (g : ℤ) (m : Site) :
    ‖offset z g‖ < ‖(m.val:ℂ)‖ := by
  have hm : m.val ≠ 0 := fun h => m.property (h.symm ▸ dvd_zero _)
  have h1 : 1 ≤ ‖(m.val:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm
  rw [offset,norm_mul,Complex.norm_of_nonneg (ContinuousMellin.attenuation_nonneg g)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
    (ContinuousMellin.attenuation_le_one _)) (by linarith)

theorem error_holo (hs : ∀ z ∈ Ω, ‖z‖ ≤ 1/4) (g : ℤ) (m : Site) :
    DifferentiableOn ℂ (fun z => relError z g m) Ω := by
  have hu : DifferentiableOn ℂ (fun z => offset z g) Ω :=
    differentiableOn_id.const_mul _
  have hp (z : ℂ) (hz : z ∈ Ω) : (m.val:ℂ)+offset z g ≠ 0 := by
    intro he
    have hh := offset_small (hs z hz) g m
    rw [eq_neg_of_add_eq_zero_left he,norm_neg] at hh
    exact lt_irrefl _ hh
  have hn (z : ℂ) (hz : z ∈ Ω) : (m.val:ℂ)-offset z g ≠ 0 :=
    sub_ne_zero.mpr (ne_of_apply_ne norm (offset_small (hs z hz) g m).ne')
  exact ((((differentiableOn_const _).div ((hu.const_add _).pow 2)
    (fun z hz => pow_ne_zero _ (hp z hz))).add
    ((differentiableOn_const _).div ((hu.const_sub _).pow 2)
      (fun z hz => pow_ne_zero _ (hn z hz)))).div_const _).const_mul _ |>.sub_const _


def baseSymbol (η : Measure Units₅) (J ξ : ℝ) (m : Site) :=
  siteWeight m * Complex.exp (s J (step 5 J) ξ * displacement (padicZ η J) J m)

theorem base_summable (η : Measure Units₅) [IsProbabilityMeasure η] (hJ : 0 < J) (ξ : ℝ) :
    Summable (fun m => ‖baseSymbol η J ξ m‖) := by
  letI : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal
  have h := AtomicMellin.summable_harmonic (AtomicMellin.summable_siteWeight 5)
    base_five_bound (padicZ_lower_bound η hJ) hJ (step_pos (by decide : (1:ℤ)<5) hJ)
    (AtomicMellin.uniformValue_pos (by decide : (1:ℤ)<5) hJ) ξ
  exact (h.congr (g:=baseSymbol η J ξ) (fun m => by
    unfold baseSymbol AtomicMellin.phase displacement s
    rw [div_eq_inv_mul (Complex.log _)] )).norm

theorem decay_summable : Summable (fun g : ℤ => decay g) := by
  apply Summable.of_nat_of_neg
  · exact SectionTen.summable_decay.congr (fun n => by simp [decay,SectionTen.decay])
  · exact SectionTen.summable_decay.congr (fun n => by simp [decay,SectionTen.decay])

theorem decay_le (x : ℝ) : decay x ≤ 1 := by
  unfold decay
  exact div_le_self zero_le_one (one_le_pow₀ (by simp))

theorem exp_bound {w : ℂ} {M : ℝ} (hw : ‖w‖ ≤ M) :
    ‖Complex.exp w - 1‖ ≤ (Real.exp M+2)*‖w‖ := by
  by_cases h : ‖w‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le h).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Real.exp_pos _).le) (norm_nonneg _))
  · apply (norm_sub_le _ _).trans
    rw [norm_one]
    have h1 := (Complex.norm_exp_le_exp_norm w).trans (Real.exp_le_exp.mpr hw)
    exact (add_le_add h1 (by norm_num : (1:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) (le_of_not_ge h))

def scaleBound (M : ℝ) (g : ℤ) :=
  (Real.exp M+2) * M * decay g + Real.exp M * attenuation g ^ 2

theorem scale_summable (M : ℝ) : Summable (scaleBound M) :=
  (decay_summable.mul_left _).add (ContinuousMellin.attenuation_summable.mul_left _)

theorem increment_bound {w : ℂ} {M : ℝ} (hM : 0 ≤ M) (hz : ‖z‖ ≤ 1/4)
    (g : ℤ) (m : Site) (hw : ‖w‖ ≤ M*decay g) :
    ‖(1 + relError z g m) * Complex.exp w - 1‖ ≤ scaleBound M g := by
  have h' := hw.trans (mul_le_of_le_one_right hM (decay_le _))
  have herr : ‖relError z g m‖ ≤ attenuation g ^ 2 :=
    (ContinuousMellin.relError_uniform hz g m).trans (mul_le_of_le_one_left
      (by positivity) (by nlinarith [norm_nonneg z]))
  rw [show (1+relError z g m) * Complex.exp w - 1 =
    (Complex.exp w - 1) + Complex.exp w * relError z g m by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,scaleBound,mul_assoc _ M]
  exact add_le_add ((exp_bound h').trans (mul_le_mul_of_nonneg_left hw (by positivity)))
    (mul_le_mul ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr h'))
      herr (norm_nonneg _) (Real.exp_pos _).le)

theorem symbol_bound {η : Measure Units₅} {J : ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hz : ‖z‖ ≤ 1/4)
    (hd : ∀ g m, ‖d g m‖ ≤ M / (1+|(g:ℝ)|)^2)
    (ξ : ℝ) (g : ℤ) (m : Site) :
    ‖siteSymbol η J z d ξ g m‖ ≤
      ‖baseSymbol η J ξ m‖ * scaleBound (‖s J (step 5 J) ξ‖ * M) g := by
  unfold siteSymbol baseSymbol
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply increment_bound (by positivity) hz
  rw [norm_mul,mul_assoc,decay,mul_one_div]
  exact mul_le_mul_of_nonneg_left (hd g m) (norm_nonneg _)

/-- The Mellin correction is analytic in the common offset parameter
at each real frequency. The sample bound is uniform on that disk. -/
theorem Q_holo (η : Measure Units₅) [IsProbabilityMeasure η] {J M : ℝ}
    (hJ : 0 < J) (U : ℝ) (B : ℝ → ℝ) (hM : 0 ≤ M)
    (hΩ : IsOpen Ω) (hs : ∀ z ∈ Ω, ‖z‖ ≤ 1/4) {D : ℂ → Samples}
    (hb : ∀ z ∈ Ω, ∀ g m, ‖D z g m‖ ≤ M / (1+|(g:ℝ)|)^2)
    (hd : ∀ g m, DifferentiableOn ℂ (fun z => D z g m) Ω) :
    Holomorphic Ω (fun z => Q η J U B z (D z)) := by
  intro ξ
  let L := ‖s J (step 5 J) ξ‖ * M
  let G (g : ℤ) (z : ℂ) := twist ξ g * ∑' m, siteSymbol η J z (D z) ξ g m
  have hw := base_summable η hJ ξ
  have ha (g : ℤ) : DifferentiableOn ℂ (G g) Ω := by
    apply DifferentiableOn.const_mul
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F:=fun m z => siteSymbol η J z (D z) ξ g m)
      (hw.mul_right (scaleBound L g)) _ hΩ
      (fun m z hz => symbol_bound hM (hs z hz) (hb z hz) ξ g m)
    intro m
    exact (((((error_holo hs g m).const_add 1).mul
      ((hd g m).const_mul (s J (step 5 J) ξ)).cexp).sub_const 1).const_mul _)
  have hb' (g : ℤ) (z : ℂ) (hz : z ∈ Ω) :
      ‖G g z‖ ≤ (∑' m, ‖baseSymbol η J ξ m‖) * scaleBound L g := by
    unfold G
    rw [norm_mul,ContinuousMellin.twist_norm,one_mul]
    exact tsum_of_norm_bounded (hw.hasSum.mul_right (scaleBound L g))
      (fun m => symbol_bound hM (hs z hz) (hb z hz) ξ g m)
  exact (Complex.differentiableOn_tsum_of_summable_norm
    ((scale_summable L).mul_left _) ha hΩ hb').const_mul _

#print axioms Q_holo
#print axioms Q_hermitian

end
end SectionNine

