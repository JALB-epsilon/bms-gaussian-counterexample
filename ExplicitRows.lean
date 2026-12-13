import AtomicSupport

/-!
# Fourier rows of the atomic increment

The profiles use the original frequency variable. Thus φ(v) is Φ(σv),
Ψ(v) is the translated and scaled positive side interval, and ν(v)
is the probability on residues. The estimates on three explicit real
integrals enter only at the final constructor.
-/

namespace AbsoluteMoment.Atomic

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {φ : ℝ → ℝ} {ν : ℝ → FiveResidue → ℝ} {Ψ : ℝ → ℂ}

/-- After extension from the central interval, the probabilities remain
even and continuous coordinatewise. They may be held constant past its ends. -/
structure ResidueData (ν : ℝ → FiveResidue → ℝ) : Prop where
  positive : ∀ v u, 0 < ν v u
  mass : ∀ v, HasSum (ν v) 1
  continuous : ∀ u, Continuous (fun v => ν v u)
  even : ∀ v u, ν (-v) u = ν v u

structure CentralData (φ : ℝ → ℝ) : Prop where
  continuous : Continuous φ
  origin : φ 0 = 1
  even : ∀ v, φ (-v) = φ v
  support : ∀ v, 1 ≤ |v| → φ v = 0

structure SideData (Ψ : ℝ → ℂ) : Prop where
  continuous : Continuous Ψ
  support : ∀ v, v ∉ Icc (1:ℝ) 2 → Ψ v = 0

def residueTransform (ν : ℝ → FiveResidue → ℝ) (q : ℤ) (v : ℝ) : ℂ :=
  ∑' u, phase (2*π*q) (fiveRep u) * ν v u

def cellIndex (t : ℝ) : ℤ := ⌊(t + π)/(2*π)⌋

def cellOffset (t : ℝ) := t - 2*π*cellIndex t

def mainCells (φ : ℝ → ℝ) (ν : ℝ → FiveResidue → ℝ) (t : ℝ) : ℂ :=
  φ (cellOffset t) * residueTransform ν (cellIndex t) (cellOffset t)

def sideCells (Ψ : ℝ → ℂ) (ν : ℝ → FiveResidue → ℝ) (t : ℝ) : ℂ :=
  Ψ (cellOffset t) * residueTransform ν (cellIndex t) 0

def cellWeight (σ : ℝ) (ν : ℝ → FiveResidue → ℝ) (u : FiveResidue) : ℝ :=
  ν 0 u / σ

def centralBracket (σ : ℝ) (φ : ℝ → ℝ) (j : FiveResidue × ℤ) : ℝ :=
  σ / (2*π) * (∫ v : ℝ, phase (-v) (loc fiveRep j) * (φ v : ℂ)).re

def residueBracket (σ : ℝ) (φ : ℝ → ℝ) (ν : ℝ → FiveResidue → ℝ)
    (j : FiveResidue × ℤ) : ℝ :=
  σ / (2*π) * (∫ v : ℝ, phase (-v) (loc fiveRep j) * (φ v : ℂ) *
    ((ν v j.1 / ν 0 j.1 - 1 : ℝ) : ℂ)).re

def sideBracket (σ : ℝ) (Ψ : ℝ → ℂ) (j : FiveResidue × ℤ) : ℝ :=
  2 * (σ / (2*π)) * (∫ v : ℝ, phase (-v) (loc fiveRep j) * Ψ v).re

private theorem phase_neg_local (t x : ℝ) : phase (-t) x = conj (phase t x) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]

private theorem norm_phase_weight (hν : ResidueData ν) (q : ℤ) (v : ℝ) (u : FiveResidue) :
    ‖phase (2*π*q) (fiveRep u) * (ν v u : ℂ)‖ ≤ ν v u := by
  have hn : ‖phase (2*π*q) (fiveRep u)‖ = 1 := by
    simpa [phase] using Complex.norm_exp_ofReal_mul_I (2*π*q * fiveRep u)
  rw [norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hν.positive v u)]

theorem ResidueData.hasSum (hν : ResidueData ν) (q : ℤ) (v : ℝ) :
    HasSum (fun u => phase (2*π*q) (fiveRep u) * (ν v u : ℂ)) (residueTransform ν q v) :=
  ((hν.mass v).summable.of_norm_bounded (norm_phase_weight hν q v)).hasSum

theorem ResidueData.norm_le (hν : ResidueData ν) (q : ℤ) (v : ℝ) :
    ‖residueTransform ν q v‖ ≤ 1 :=
  (hν.hasSum q v).norm_le_of_bounded (hν.mass v) (norm_phase_weight hν q v)

theorem ResidueData.zero (hν : ResidueData ν) (v : ℝ) : residueTransform ν 0 v = 1 := by
  apply (hν.hasSum 0 v).unique
  simpa [phase] using Complex.hasSum_ofReal.mpr (hν.mass v)

theorem ResidueData.conj_neg (hν : ResidueData ν) (q : ℤ) (v : ℝ) :
    conj (residueTransform ν (-q) v) = residueTransform ν q v := by
  have h : HasSum (fun u => conj (phase (2*π*((-q : ℤ) : ℝ)) (fiveRep u) * (ν v u : ℂ)))
      (conj (residueTransform ν (-q) v)) := by
    rw [Complex.hasSum_conj, starRingEnd_self_apply]
    exact hν.hasSum (-q) v
  apply HasSum.unique _ (hν.hasSum q v)
  simpa only [Int.cast_neg, mul_neg, phase_neg_local, map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply] using h

theorem ResidueData.evenTransform (hν : ResidueData ν) (q : ℤ) (v : ℝ) :
    residueTransform ν q (-v) = residueTransform ν q v := by
  simp only [residueTransform, hν.even]

theorem cellCoordinates (q : ℤ) (v : ℝ) (hv : -π ≤ v) (hv' : v < π) :
    cellIndex (2*π*q+v) = q ∧ cellOffset (2*π*q+v) = v := by
  have h : cellIndex (2*π*q+v) = q := by
    rw [cellIndex, Int.floor_eq_iff]
    have hp : 0 < 2 * π := by positivity
    rw [le_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> linarith
  exact ⟨h, by rw [cellOffset, h]; ring⟩

theorem mainCells_apply (φ : ℝ → ℝ) (ν : ℝ → FiveResidue → ℝ)
    (q : ℤ) (v : ℝ) (hv : -π ≤ v) (hv' : v < π) :
    mainCells φ ν (2*π*q+v) = (φ v : ℂ) * residueTransform ν q v := by
  obtain ⟨h, h'⟩ := cellCoordinates q v hv hv'
  rw [mainCells, h, h']

theorem sideCells_apply (Ψ : ℝ → ℂ) (ν : ℝ → FiveResidue → ℝ)
    (q : ℤ) (v : ℝ) (hv : -π ≤ v) (hv' : v < π) :
    sideCells Ψ ν (2*π*q+v) = Ψ v * residueTransform ν q 0 := by
  obtain ⟨h, h'⟩ := cellCoordinates q v hv hv'
  rw [sideCells, h, h']


/-- A finite set of residues controls the error by its omitted mass. -/
theorem ResidueData.finite_tail (hν : ResidueData ν) (q : ℤ) (v : ℝ) (s : Finset FiveResidue) :
    dist (residueTransform ν q v) (∑ u ∈ s, phase (2*π*q) (fiveRep u) * (ν v u : ℂ)) ≤
    1 - ∑ u ∈ s, ν v u := by
  classical
  have hz := hν.hasSum q v
  have hm := hν.mass v
  have hza := hz.summable.sum_add_tsum_compl (s := s)
  have hma := hm.summable.sum_add_tsum_compl (s := s)
  rw [hz.tsum_eq] at hza
  rw [hm.tsum_eq] at hma
  rw [dist_eq_norm, ← hza, ← hma, add_sub_cancel_left, add_sub_cancel_left]
  exact (hz.summable.subtype (s : Set FiveResidue)ᶜ).hasSum.norm_le_of_bounded
    (hm.summable.subtype (s : Set FiveResidue)ᶜ).hasSum
    (fun u => norm_phase_weight hν q v u)

/-- Coordinate continuity plus total mass one suffices for continuity of the transform. -/
theorem ResidueData.continuousTransform (hν : ResidueData ν) (q : ℤ) :
    Continuous (residueTransform ν q) := by
  classical
  rw [continuous_iff_continuousAt]
  intro v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv : Tendsto (fun s : Finset FiveResidue => ∑ u ∈ s, ν v u) atTop (𝓝 1) :=
    hν.mass v
  obtain ⟨s, hs⟩ := (hv.eventually (lt_mem_nhds (show 1 - ε / 3 < 1 by linarith))).exists
  let A (w : ℝ) := ∑ u ∈ s, phase (2*π*q) (fiveRep u) * (ν w u : ℂ)
  have hA : Continuous A := by
    exact continuous_finset_sum s (fun u _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (hν.continuous u)))
  have hM : Continuous (fun w => ∑ u ∈ s, ν w u) :=
    continuous_finset_sum s (fun u _ => hν.continuous u)
  have h1 := Metric.tendsto_nhds.mp (hA.tendsto v) (ε/3) (by positivity)
  have h2 := (hM.tendsto v).eventually
      (lt_mem_nhds (show 1 - ε/3 < ∑ u ∈ s, ν v u from hs))
  filter_upwards [h1,h2] with w hw hw'
  have hnw : dist (residueTransform ν q w) (A w) ≤ 1 - ∑ u ∈ s, ν w u :=
    hν.finite_tail q w s
  have hnv : dist (residueTransform ν q v) (A v) ≤ 1 - ∑ u ∈ s, ν v u :=
    hν.finite_tail q v s
  have het := dist_triangle (residueTransform ν q w) (A w) (residueTransform ν q v)
  have he := dist_triangle (A w) (A v) (residueTransform ν q v)
  rw [dist_comm (A v)] at he
  change 1 - ε/3 < ∑ u ∈ s, ν v u at hs
  change 1 - ε/3 < ∑ u ∈ s, ν w u at hw'
  linarith


private theorem cell_decomp (t : ℝ) :
    ∃ q : ℤ, ∃ v : ℝ, -π ≤ v ∧ v < π ∧ t = 2*π*q + v := by
  have h1 : (cellIndex t : ℝ) ≤ (t + π)/(2*π) := Int.floor_le _
  have h2 : (t + π)/(2*π) < (cellIndex t : ℝ)+1 := Int.lt_floor_add_one _
  have hp : 0 < 2 * π := by positivity
  rw [le_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp] at h2
  exact ⟨cellIndex t, t - 2*π*cellIndex t, by linarith, by linarith, by ring⟩

/-- At the left endpoint the reflected point belongs to the next cell,
where both side profiles vanish. -/
theorem sideCells_reflect (hΨ : SideData Ψ) (ν : ℝ → FiveResidue → ℝ)
    (q : ℤ) (v : ℝ) (hv : -π ≤ v) (hv' : v < π) :
    sideCells Ψ ν (-(2*π*q+v)) = Ψ (-v) * residueTransform ν (-q) 0 := by
  rcases hv.eq_or_lt with h | h
  · subst v
    have he : -(2*π*(q:ℝ) + -π) = 2*π*((1-q : ℤ) : ℝ) + -π := by push_cast; ring
    rw [he, sideCells_apply Ψ ν (1-q) (-π) le_rfl (by linarith [Real.pi_pos]), neg_neg,
        hΨ.support (-π) (fun h => by linarith [Real.pi_pos, h.1]),
        hΨ.support π (fun h => by linarith [Real.pi_gt_three, h.2]), zero_mul, zero_mul]
  · have he : -(2*π*(q:ℝ) + v) = 2*π*((-q : ℤ) : ℝ) + -v := by push_cast; ring
    rw [he]
    exact sideCells_apply Ψ ν (-q) (-v) (by linarith) (by linarith)

theorem cells_separated (hφ : CentralData φ) (hΨ : SideData Ψ)
    (ν : ℝ → FiveResidue → ℝ) : Separated (mainCells φ ν) (sideCells Ψ ν) := by
  intro t
  obtain ⟨q, v, hv, hv', rfl⟩ := cell_decomp t
  rw [mainCells_apply φ ν q v hv hv', sideCells_apply Ψ ν q v hv hv',
      sideCells_reflect hΨ ν q v hv hv']
  by_cases h : 1 ≤ |v|
  · rw [hφ.support v h, Complex.ofReal_zero, zero_mul]
    rcases le_total v 0 with hv0 | hv0
    · simp [hΨ.support v (fun h => by linarith [h.1])]
    · simp [hΨ.support (-v) (fun h => by linarith [h.1])]
  · have hz := abs_lt.mp (lt_of_not_ge h)
    simp [hΨ.support v (fun h => by linarith [hz.2, h.1]),
      hΨ.support (-v) (fun h => by linarith [hz.1, h.1])]

theorem mainCells_grid (hφ : CentralData φ) (ν : ℝ → FiveResidue → ℝ) (q : ℤ) :
    mainCells φ ν (2*π*q) = residueTransform ν q 0 := by
  simpa only [add_zero, hφ.origin, Complex.ofReal_one, one_mul] using
    mainCells_apply φ ν q 0 (by linarith [Real.pi_pos]) Real.pi_pos

theorem cells_origin (hφ : CentralData φ) (hν : ResidueData ν) (hΨ : SideData Ψ) :
    glue (mainCells φ ν) (sideCells Ψ ν) 0 = 1 := by
  have hm : mainCells φ ν 0 = 1 := by simpa [hν.zero] using mainCells_grid hφ ν 0
  have hs : sideCells Ψ ν 0 = 0 := by
    simpa [hΨ.support 0 (by simp)] using sideCells_apply Ψ ν 0 0
      (by linarith [Real.pi_pos]) Real.pi_pos
  simp [glue, hm, hs]

def explicitRow (φ : ℝ → ℝ) (ν : ℝ → FiveResidue → ℝ) (Ψ : ℝ → ℂ)
    (u : FiveResidue) (v : ℝ) : ℂ :=
  (φ v : ℂ) * (ν v u : ℂ) + (Ψ v + conj (Ψ (-v))) * (ν 0 u : ℂ)

theorem cells_synthesis (φ : ℝ → ℝ) (hν : ResidueData ν) (hΨ : SideData Ψ)
    (q : ℤ) (v : ℝ) (hv : -π ≤ v) (hv' : v < π) :
    HasSum (fun u => phase (2*π*q) (fiveRep u) * explicitRow φ ν Ψ u v)
      (glue (mainCells φ ν) (sideCells Ψ ν) (2*π*q+v)) := by
  rw [glue, mainCells_apply φ ν q v hv hv', sideCells_apply Ψ ν q v hv hv',
      sideCells_reflect hΨ ν q v hv hv', map_mul, hν.conj_neg, add_assoc, ← add_mul]
  have hs := ((hν.hasSum q v).mul_left (φ v : ℂ)).add
      ((hν.hasSum q 0).mul_left (Ψ v + conj (Ψ (-v))))
  exact hs.congr_fun (fun u => by dsimp only [explicitRow]; ring)


theorem row_zero_outside (hφ : CentralData φ) (ν : ℝ → FiveResidue → ℝ)
    (hΨ : SideData Ψ) (u : FiveResidue) (v : ℝ) (hv : v ∉ Ioo (-π) π) :
    explicitRow φ ν Ψ u v = 0 := by
  have hp := Real.pi_gt_three
  have hv' : 1 ≤ |v| := by
    by_contra! h
    rcases abs_lt.mp h with ⟨h1,h2⟩
    exact hv ⟨by linarith, by linarith⟩
  have h1 : v ∉ Icc (1:ℝ) 2 := fun h => hv
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have h2 : -v ∉ Icc (1:ℝ) 2 := fun h => hv
    ⟨by linarith [h.2], by linarith [h.1]⟩
  simp [explicitRow, hφ.support v hv', hΨ.support _ h1, hΨ.support _ h2]

def twistedRow (φ : ℝ → ℝ) (ν : ℝ → FiveResidue → ℝ) (Ψ : ℝ → ℂ)
    (u : FiveResidue) (v : ℝ) :=
  phase (-v) (fiveRep u) * explicitRow φ ν Ψ u v

theorem continuous_twistedRow (hφ : CentralData φ) (hν : ResidueData ν) (hΨ : SideData Ψ)
    (u : FiveResidue) : Continuous (twistedRow φ ν Ψ u) := by
  unfold twistedRow phase explicitRow
  have h1 := hφ.continuous
  have h2 := hν.continuous u
  have h3 := hΨ.continuous
  fun_prop

def torusRow (hφ : CentralData φ) (hν : ResidueData ν) (hΨ : SideData Ψ)
    (u : FiveResidue) : C(AddCircle (2 * π), ℂ) where
  toFun := AddCircle.liftIco (2*π) (-π) (twistedRow φ ν Ψ u)
  continuous_toFun := by
    apply AddCircle.liftIco_continuous _ (continuous_twistedRow hφ hν hΨ u).continuousOn
    rw [show -π + 2 * π = π by ring, twistedRow, twistedRow,
        row_zero_outside hφ ν hΨ u (-π) (by simp),
        row_zero_outside hφ ν hΨ u π (by simp), mul_zero, mul_zero]

theorem torusRow_apply (hφ : CentralData φ) (hν : ResidueData ν) (hΨ : SideData Ψ)
    (u : FiveResidue) (v : ℝ) (hv : -π ≤ v) (hv' : v < π) :
    torusRow hφ hν hΨ u (v : AddCircle (2*π)) =
        phase (-v) (fiveRep u) * explicitRow φ ν Ψ u v := by
  change AddCircle.liftIco (2*π) (-π) (twistedRow φ ν Ψ u) (v : AddCircle (2*π)) =
    twistedRow φ ν Ψ u v
  exact AddCircle.liftIco_coe_apply ⟨hv, by linarith⟩

private theorem row_phase (u : FiveResidue) (k : ℤ) (v : ℝ) :
    fourier (-k) (v : AddCircle (2*π)) * phase (-v) (fiveRep u) =
      phase (-v) (loc fiveRep (u,k)) := by
  rw [fourier_coe_apply]
  unfold phase loc
  rw [← Complex.exp_add]
  congr 1
  dsimp
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

/-- The twist by the fractional part changes the integer Fourier index k to x = u + k. -/
theorem coefficient_integral (hφ : CentralData φ) (hν : ResidueData ν) (hΨ : SideData Ψ)
    (u : FiveResidue) (k : ℤ) :
    fourierCoeff (torusRow hφ hν hΨ u) k =
      ((1/(2*π) : ℝ) : ℂ) * ∫ v : ℝ, phase (-v) (loc fiveRep (u,k)) * explicitRow φ ν Ψ u v := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-π), show -π + 2 * π = π by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ico]
  erw [Complex.real_smul]
  congr 1
  trans ∫ v in Ico (-π) π, phase (-v) (loc fiveRep (u,k)) * explicitRow φ ν Ψ u v
  · apply setIntegral_congr_fun measurableSet_Ico
    intro v hv
    dsimp only
    rw [smul_eq_mul, torusRow_apply hφ hν hΨ u v hv.1 hv.2, ← mul_assoc, row_phase]
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    rw [row_zero_outside hφ ν hΨ u v (fun h => hv (Ioo_subset_Ico_self h)), mul_zero]


private theorem interval_integrable (f : ℝ → ℂ) (hf : Continuous f)
    (hs : ∀ v, v ∉ Icc (-2:ℝ) 2 → f v = 0) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-2:ℝ) 2) isCompact_Icc
  exact fun v hv => by_contra fun h => hv (hs v h)

private theorem even_integral_real (f : ℝ → ℂ) (h : ∀ v, f (-v) = conj (f v)) :
    ((∫ v, f v).re : ℂ) = ∫ v, f v := by
  rw [← Complex.conj_eq_iff_re]
  erw [← integral_conj (f := f)]
  simpa only [h] using integral_neg_eq_self f volume

private theorem conj_reflected_integral (f : ℝ → ℂ) :
    (∫ v, conj (f (-v))) = conj (∫ v, f v) := by
  erw [integral_conj (f := fun x => f (-x)), integral_neg_eq_self f volume]

private theorem central_zero (hφ : CentralData φ) (v : ℝ) (hv : v ∉ Icc (-2:ℝ) 2) :
    φ v = 0 := by
  apply hφ.support
  by_contra! h
  rcases abs_lt.mp h with ⟨h1,h2⟩
  exact hv ⟨by linarith, by linarith⟩

theorem torusRow_coeff {σ : ℝ} (hσ : 0 < σ)
    (hφ : CentralData φ) (hν : ResidueData ν) (hΨ : SideData Ψ)
    (u : FiveResidue) (k : ℤ) :
    fourierCoeff (torusRow hφ hν hΨ u) k =
      ((cellWeight σ ν u * (centralBracket σ φ (u,k) + residueBracket σ φ ν (u,k) +
        sideBracket σ Ψ (u,k)) : ℝ) : ℂ) := by
  let x := loc fiveRep (u,k)
  let B (v : ℝ) := phase (-v) x * (φ v : ℂ)
  let E (v : ℝ) := B v * ((ν v u / ν 0 u - 1 : ℝ) : ℂ)
  let G (v : ℝ) := phase (-v) x * Ψ v
  let H (v : ℝ) := conj (G (-v))
  have hB : Continuous B := by
    have h := hφ.continuous
    unfold B phase
    fun_prop
  have hE : Continuous E := by
    have h := hν.continuous u
    unfold E
    fun_prop
  have hG : Continuous G := by
    have h := hΨ.continuous
    unfold G phase
    fun_prop
  have hH : Continuous H := by unfold H; fun_prop
  have iB : Integrable B :=
    interval_integrable B hB (fun v hv => by simp [B, central_zero hφ v hv])
  have iE : Integrable E :=
    interval_integrable E hE (fun v hv => by simp [E, B, central_zero hφ v hv])
  have iG : Integrable G := by
    apply interval_integrable G hG
    intro v hv
    have h : v ∉ Icc (1:ℝ) 2 := fun hg => hv ⟨by linarith [hg.1], hg.2⟩
    simp [G, hΨ.support v h]
  have iH : Integrable H := by
    apply interval_integrable H hH
    intro v hv
    have h : -v ∉ Icc (1:ℝ) 2 := fun hg => hv ⟨by linarith [hg.2], by linarith [hg.1]⟩
    simp [H, G, hΨ.support _ h]
  have hBsymm (v : ℝ) : B (-v) = conj (B v) := by
    unfold B
    rw [phase_neg_local (-v), hφ.even, map_mul, Complex.conj_ofReal]
  have hEsymm (v : ℝ) : E (-v) = conj (E v) := by
    unfold E
    rw [map_mul, hBsymm, hν.even, Complex.conj_ofReal]
  have hreB := even_integral_real B hBsymm
  have hreE := even_integral_real E hEsymm
  have hGH : (∫ v, G v) + (∫ v, H v) = ((2 * (∫ v, G v).re : ℝ) : ℂ) := by
    unfold H
    rw [conj_reflected_integral, Complex.add_conj]
  have hform (v : ℝ) :
      phase (-v) x * explicitRow φ ν Ψ u v =
        (ν 0 u : ℂ) * (B v + E v + (G v + H v)) := by
    have hn := Complex.ofReal_ne_zero.mpr (hν.positive 0 u).ne'
    dsimp only [H, G, E, B, explicitRow]
    rw [map_mul, ← phase_neg_local, neg_neg]
    push_cast
    field_simp
    ring
  rw [coefficient_integral]
  change ((1/(2*π) : ℝ) : ℂ) * (∫ v : ℝ, phase (-v) x * explicitRow φ ν Ψ u v) =
      (((ν 0 u / σ) * (σ / (2*π) * (∫ v, B v).re +
        σ / (2*π) * (∫ v, E v).re + 2 * (σ / (2*π)) * (∫ v, G v).re) : ℝ) : ℂ)
  simp_rw [hform]
  erw [integral_const_mul, integral_add (iB.add iE) (iG.add iH),
    integral_add iB iE, integral_add iG iH, hGH]
  push_cast
  rw [hreB, hreE]
  have hn := Complex.ofReal_ne_zero.mpr hσ.ne'
  field_simp


/-- Construction of the Fourier rows. The remaining bounds concern explicit
whole-line integrals of φ, its residue modulation, and Ψ. -/
def explicitRows {σ : ℝ} (hσ : 0 < σ)
    (hφ : CentralData φ) (hν : ResidueData ν) (hΨ : SideData Ψ) (r : ℕ → ℝ)
    (hcorr : ∀ n : ℕ, 0 < n → Integrable (side n (sideCells Ψ ν)) ∧
      (∫ t, side n (sideCells Ψ ν) t) = r n / σ)
    (hB : ∀ j, 0 < centralBracket σ φ j)
    (herr : ∀ j, |residueBracket σ φ ν j| + |sideBracket σ Ψ j| ≤ centralBracket σ φ j / 2)
    (henv : Summable (fun j : FiveResidue × ℤ =>
      cellWeight σ ν j.1 * centralBracket σ φ j * (1 + |loc fiveRep j|))) :
    Rows fiveRep σ (mainCells φ ν) r where
  g := sideCells Ψ ν
  sep := cells_separated hφ hΨ ν
  origin := cells_origin hφ hν hΨ
  correction := hcorr
  w := cellWeight σ ν
  B := centralBracket σ φ
  e := residueBracket σ φ ν
  d := sideBracket σ Ψ
  posW u := div_pos (hν.positive 0 u) hσ
  posB := hB
  errors := herr
  envelope := henv
  F := torusRow hφ hν hΨ
  row := explicitRow φ ν Ψ
  coeff := torusRow_coeff hσ hφ hν hΨ
  twist := torusRow_apply hφ hν hΨ
  synthesis := cells_synthesis φ hν hΨ

#print axioms ResidueData.continuousTransform
#print axioms ResidueData.norm_le
#print axioms ResidueData.conj_neg
#print axioms mainCells_apply
#print axioms sideCells_apply
#print axioms cells_separated
#print axioms cells_synthesis
#print axioms torusRow_apply
#print axioms torusRow_coeff
#print axioms explicitRows

end
end AbsoluteMoment.Atomic
