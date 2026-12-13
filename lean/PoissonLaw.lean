import FiveConvolution
import ReturnBridge

/-! # Compound Poisson realization on ℤ[1/5] modulo ℤ -/
open Set Real Complex Filter MeasureTheory
open AbsoluteMoment.Atomic AtomicMellin FiveConvolution
open scoped Padic Topology
noncomputable section
namespace PoissonLaw
local notation "H" => FiveResidue

def jump (n : ℕ) (u : Units₅) : H := by
  let x := (representative n u : ℝ) / (5:ℝ)^(n+1)
  refine ⟨x, ⟨n+1, representative n u, mul_div_cancel₀ _ (by positivity)⟩, ?_, ?_⟩
  · unfold x representative
    positivity
  · rw [div_lt_one (by positivity)]
    unfold representative
    exact_mod_cast ZMod.val_lt (PadicInt.toZModPow (n+1) u.val)

lemma jump_rep (n : ℕ) (u : Units₅) :
    fiveRep (jump n u) = (representative n u : ℝ) / (5:ℝ)^(n+1) := rfl


lemma representative_cast {m n : ℕ} (h : m ≤ n) (u : Units₅) :
    (representative n u : ZMod (5^(m+1))) = (representative m u : ZMod (5^(m+1))) := by
  rw [representative, representative, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
    ← ZMod.cast_eq_val, PadicInt.cast_toZModPow _ _ (Nat.succ_le_succ h)]

lemma representative_unit (n : ℕ) (u : Units₅) : ¬ 5 ∣ representative n u := by
  intro h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (representative n u) (5^(0+1))).mpr (by simpa using h)
  rw [representative_cast (Nat.zero_le n)] at hz
  exact first_representative_unit u (by simpa using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)

lemma jump_depth (n : ℕ) (u : Units₅) : depth (jump n u) = n+1 := by
  have hu : depth (jump n u) ≤ n+1 := (depth_le _ _).mpr
    ⟨representative n u, by rw [jump_rep, mul_div_cancel₀ _ (by positivity)]⟩
  have hl : ¬ depth (jump n u) ≤ n := by
    intro h
    obtain ⟨k,hk⟩ := (depth_le _ _).mp h
    rw [jump_rep, pow_succ] at hk
    apply representative_unit n u
    refine ⟨k, ?_⟩
    have he : (representative n u : ℝ) = 5 * k := by
      field_simp at hk
      linarith
    exact_mod_cast he
  omega

local instance : MeasurableSpace H := ⊤
local instance : MeasurableSingletonClass H := ⟨fun _ => trivial⟩

lemma jump_measurable (n : ℕ) : Measurable (jump n) := by
  apply measurable_to_countable
  intro y
  have he : jump n ⁻¹' {jump n y} = representative n ⁻¹' {representative n y} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      have h' := congrArg fiveRep h
      rw [jump_rep, jump_rep, div_left_inj' (by positivity)] at h'
      exact_mod_cast h'
    · intro h
      apply Subtype.ext
      change fiveRep (jump n u) = fiveRep (jump n y)
      rw [jump_rep, jump_rep, h]
  rw [he]
  exact (representative_measurable n) (measurableSet_singleton _)

variable (η : Measure Units₅) [IsProbabilityMeasure η]

def level (n : ℕ) (x : H) : ℝ := (η.map (jump n)).real {x}

omit [IsProbabilityMeasure η] in
lemma level_eq (n : ℕ) (x : H) : level η n x = η.real {u | jump n u = x} := by
  rw [level, measureReal_def, Measure.map_apply (jump_measurable n) (measurableSet_singleton _)]
  rfl

omit [IsProbabilityMeasure η] in
lemma level_zero (n : ℕ) (x : H) (h : depth x ≠ n+1) : level η n x = 0 := by
  rw [level_eq, show {u | jump n u = x} = ∅ by
    ext u
    simp only [mem_setOf_eq, notMem_empty, iff_false]
    exact fun he => h (he ▸ jump_depth n u), measureReal_empty]

theorem level_mass (n : ℕ) : Mass (level η n) 1 := by
  letI := Measure.isProbabilityMeasure_map (μ := η) (jump_measurable n).aemeasurable
  have h : (∑' x, level η n x) = 1 := by
    simpa [level] using (integral_countable' (integrable_const (μ := η.map (jump n)) (1:ℝ))).symm
  refine ⟨fun _ => measureReal_nonneg, ?_⟩
  have hs : Summable (level η n) := by
    by_contra hx
    rw [tsum_eq_zero_of_not_summable hx] at h
    norm_num at h
  exact h ▸ hs.hasSum

theorem transform_level (q : ℤ) (n : ℕ) :
    transform (level η n) q = ∫ u, FiveConvolution.character q (jump n u) ∂η := by
  letI := Measure.isProbabilityMeasure_map (μ := η) (jump_measurable n).aemeasurable
  have hi : Integrable (FiveConvolution.character q) (η.map (jump n)) := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun x => (FiveConvolution.character_norm q x).le
  rw [← integral_map (jump_measurable n).aemeasurable hi.aestronglyMeasurable,
    integral_countable' hi, transform]
  exact tsum_congr fun x => by rw [mul_comm, level]; exact Complex.real_smul.symm

/-! ## The character of a jump as its depth changes -/

lemma character_first (q : ℤ) (u : Units₅) :
    FiveConvolution.character (5*q) (jump 0 u) = 1 := by
  rw [FiveConvolution.character, AbsoluteMoment.Atomic.phase, jump_rep]
  convert Complex.exp_int_mul_two_pi_mul_I (q * representative 0 u) using 2
  push_cast
  ring

lemma character_succ (q : ℤ) (n : ℕ) (u : Units₅) :
    FiveConvolution.character (5*q) (jump (n+1) u) =
    FiveConvolution.character q (jump n u) := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    (representative_cast (Nat.le_succ n) u).symm
  have he : fiveRep (jump (n+1) u) = (fiveRep (jump n u) + k) / 5 := by
    rw [jump_rep, jump_rep, pow_succ _ (n+1), div_mul_eq_div_div, sub_eq_iff_eq_add.mp hk]
    push_cast
    field_simp
    ring
  rw [FiveConvolution.character, FiveConvolution.character, AbsoluteMoment.Atomic.phase, AbsoluteMoment.Atomic.phase, he]
  calc
    _ = cexp ((↑(2 * π * q : ℝ) : ℂ) * ↑(fiveRep (jump n u)) * I +
        ↑(q*k : ℤ) * (2 * ↑π * I)) := by
      congr 1
      push_cast
      ring
    _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma character_site (m : Sites 5) (n : ℕ) (u : Units₅) :
    FiveConvolution.character m.val (jump n u) =
    AtomicMellin.character n m (representative n u) := by
  rw [FiveConvolution.character, AbsoluteMoment.Atomic.phase, jump_rep, AtomicMellin.character]
  congr 1
  push_cast
  ring

theorem level_first (q : ℤ) : transform (level η 0) (5*q) = 1 := by
  simp [transform_level, character_first]

theorem level_succ (q : ℤ) (n : ℕ) :
    transform (level η (n+1)) (5*q) = transform (level η n) q := by
  simp [transform_level, character_succ]

theorem level_site (m : Sites 5) (n : ℕ) :
    1 - transform (level η n) m.val =
    ∫ u, 1 - AtomicMellin.character n m (representative n u) ∂η := by
  have hi : Integrable (fun u => AtomicMellin.character n m (representative n u)) η := by
    have hm := (measurable_of_countable (AtomicMellin.character n m)).comp
      (representative_measurable n)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun u => by rw [← character_site, FiveConvolution.character_norm]
  rw [integral_sub (integrable_const _) hi, transform_level]
  simp [character_site]

theorem level_norm (q : ℤ) (n : ℕ) : ‖transform (level η n) q‖ ≤ 1 := by
  rw [transform_level]
  simpa using norm_integral_le_of_norm_le_const (μ := η)
    (Eventually.of_forall (fun u => (FiveConvolution.character_norm q (jump n u)).le))

/-! ## The Lévy measure and its Fourier exponent -/

open ReturnBridge (rho_pos rho_lt)
variable {J A : ℝ}

def rateAt (J A : ℝ) (n : ℕ) : ℝ := A * rho 5 J ^ n

def total (J A : ℝ) : ℝ := A * (1 - rho 5 J)⁻¹

def intensity (J A : ℝ) : H → ℝ := mix (rateAt J A) (level η)

def law (J A : ℝ) : H → ℝ := compound (intensity η J A) (total J A)

lemma rate_nonneg (hA : 0 ≤ A) (n : ℕ) : 0 ≤ rateAt J A n :=
  mul_nonneg hA (pow_nonneg (rho_pos J).le _)

lemma rate_sum (hJ : 0 < J) (A : ℝ) : HasSum (rateAt J A) (total J A) :=
  (hasSum_geometric_of_lt_one (rho_pos J).le (rho_lt hJ)).mul_left A

lemma rate_sum' (hJ : 0 < J) (A : ℝ) :
    HasSum (fun n => rateAt J A n * 1) (total J A) := by
  simpa only [mul_one] using rate_sum hJ A

theorem intensity_mass (hJ : 0 < J) (hA : 0 ≤ A) :
    Mass (intensity η J A) (total J A) :=
  mix_mass (rate_nonneg hA) (level_mass η) (rate_sum' hJ A)

theorem law_mass (hJ : 0 < J) (hA : 0 ≤ A) : Mass (law η J A) 1 :=
  compound_mass (intensity_mass η hJ hA)

def expo (J A : ℝ) (q : ℤ) := transform (intensity η J A) q - (total J A : ℂ)

def contribution (J A : ℝ) (q : ℤ) (n : ℕ) :=
  (rateAt J A n : ℂ) * (transform (level η n) q - 1)

theorem sum_expo (hJ : 0 < J) (hA : 0 ≤ A) (q : ℤ) :
    HasSum (contribution η J A q) (expo η J A q) := by
  have hs : Summable (fun n => (rateAt J A n : ℂ) * transform (level η n) q) := by
    refine (rate_sum hJ A).summable.of_norm_bounded ?_
    intro n
    rw [norm_mul, Complex.norm_of_nonneg (rate_nonneg hA n)]
    exact mul_le_of_le_one_right (rate_nonneg hA n) (level_norm η q n)
  rw [expo, intensity, transform_mix (rate_nonneg hA) (level_mass η) (rate_sum' hJ A)]
  unfold contribution
  simpa only [mul_sub, mul_one, Pi.sub_def] using
    hs.hasSum.sub (Complex.hasSum_ofReal.mpr (rate_sum hJ A))

theorem expo_mul (hJ : 0 < J) (hA : 0 ≤ A) (q : ℤ) :
    expo η J A (5*q) = (rho 5 J : ℂ) * expo η J A q := by
  have h := sum_expo η hJ hA (5*q)
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add, ← (sum_expo η hJ hA q).tsum_eq,
    ← tsum_mul_left]
  rw [contribution, level_first, sub_self, mul_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [contribution, contribution, level_succ, rateAt, rateAt, pow_succ]
  push_cast
  ring

theorem expo_site (hJ : 0 < J) (hA : 0 ≤ A) (m : Sites 5) :
    expo η J A m.val = -(A * padicZ η J m) := by
  rw [← (sum_expo η hJ hA m.val).tsum_eq, padicZ_eq_rate, rate, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun n => ?_
  rw [contribution, rateLevel, ← level_site, rateAt, Complex.ofReal_mul]
  ring

theorem expo_unit (hJ : 0 < J) (hA : 0 ≤ A) (g : ℕ) (m : Sites 5) :
    expo η J A (5 ^ g * m.val) = -(A * (↑(rho 5 J ^ g) : ℂ) * padicZ η J m) := by
  induction g with
  | zero => simpa using expo_site η hJ hA m
  | succ g ih =>
    rw [pow_succ', mul_assoc, expo_mul η hJ hA, ih, pow_succ]
    push_cast
    ring

/-- The transform of the compound law for every nonzero integer frequency. -/
theorem law_transform (hJ : 0 < J) (hA : 0 ≤ A) (g : ℕ) (m : Sites 5) :
    transform (law η J A) (5 ^ g * m.val) =
      cexp (-(A * (↑(rho 5 J ^ g) : ℂ) * padicZ η J m)) := by
  rw [law, transform_compound (intensity_mass η hJ hA), ← expo_unit η hJ hA]
  rfl

/-! ## The intensity at a fixed depth -/

omit [IsProbabilityMeasure η] in
lemma intensity_at (J A : ℝ) (s : ℕ) (x : H) (h : depth x = s+1) :
    intensity η J A x = rateAt J A s * level η s x := by
  rw [intensity, mix, tsum_eq_single s]
  intro n hn
  rw [level_zero η n x (by omega), mul_zero]

omit [IsProbabilityMeasure η] in
lemma intensity_zero (J A : ℝ) (x : H) (h : depth x = 0) :
    intensity η J A x = 0 := by
  unfold intensity mix
  have hz : ∀ n, level η n x = 0 := fun n => level_zero η n x (by omega)
  simp [hz]

omit [IsProbabilityMeasure η] in
lemma shell_eq (J A : ℝ) (s : ℕ) :
    shell s (intensity η J A) = fun x => rateAt J A s * level η s x := by
  funext x
  by_cases h : depth x = s+1
  · rw [shell, if_pos h, intensity_at η J A s x h]
  rw [shell, if_neg h, level_zero η s x h, mul_zero]

theorem shell_mass (J : ℝ) (hA : 0 ≤ A) (s : ℕ) :
    Mass (shell s (intensity η J A)) (rateAt J A s) := by
  rw [shell_eq]
  refine ⟨fun x => mul_nonneg (rate_nonneg hA s) ((level_mass η s).nonneg x), ?_⟩
  simpa only [mul_one] using (level_mass η s).total.mul_left (rateAt J A s)

def shallow (J A : ℝ) (s : ℕ) := total J A - rateAt J A s * (1 - rho 5 J)⁻¹

lemma shallow_step (hJ : 0 < J) (A : ℝ) (s : ℕ) :
    shallow J A (s+1) = shallow J A s + rateAt J A s := by
  have hr := (sub_pos.mpr (rho_lt hJ)).ne'
  unfold shallow rateAt
  rw [pow_succ]
  field_simp
  ring

theorem low_mass (hJ : 0 < J) (hA : 0 ≤ A) (s : ℕ) :
    Mass (low s (intensity η J A)) (shallow J A s) := by
  refine ⟨fun x => by
    unfold low
    split
    · exact (intensity_mass η hJ hA).nonneg _
    · exact le_rfl, ?_⟩
  induction s with
  | zero =>
    have hz : low 0 (intensity η J A) = 0 := by
      funext x
      unfold low
      split
      · exact intensity_zero η J A _ (by omega)
      exact rfl
    rw [hz, show shallow J A 0 = 0 by simp [shallow,total,rateAt]]
    exact hasSum_zero
  | succ s ih =>
    have he : low (s+1) (intensity η J A) =
        low s (intensity η J A) + shell s (intensity η J A) := by
      funext x
      simp only [Pi.add_apply, low, shell]
      split_ifs <;> first | omega | simp
    rw [he, shallow_step hJ, Pi.add_def]
    exact ih.add (shell_mass η J hA s).total

/-- Quantitative projection bounds on the 5-adic unit cylinders. -/
structure CylinderBounds (lo hi : ℝ) : Prop where
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  lower : ∀ (s : ℕ) (x : H), depth x = s+1 →
    lo / (5:ℝ)^(s+1) ≤ η.real {u | jump s u = x}
  upper : ∀ (s : ℕ) (x : H), depth x = s+1 →
    η.real {u | jump s u = x} ≤ hi / (5:ℝ)^(s+1)

def P (J : ℝ) (x : H) := (rho 5 J / 5) ^ depth x

def atom (J A c : ℝ) (s : ℕ) := rateAt J A s * (c / (5:ℝ)^(s+1))

lemma atom_eq (J A c : ℝ) (s : ℕ) {x : H} (h : depth x = s+1) :
    atom J A c s = c / rho 5 J * A * P J x := by
  have hr := (rho_pos J).ne'
  rw [P, h, atom, rateAt, div_pow, pow_succ (rho 5 J)]
  field_simp

lemma P_pos (J : ℝ) (x : H) : 0 < P J x :=
  pow_pos (div_pos (rho_pos J) (by norm_num)) _

lemma P_le_one (hJ : 0 < J) (x : H) : P J x ≤ 1 :=
  pow_le_one₀ (div_nonneg (rho_pos J).le (by norm_num)) (by linarith [rho_lt hJ])

lemma P_anti (hJ : 0 < J) {x y : H} (h : depth x ≤ depth y) : P J y ≤ P J x :=
  pow_le_pow_of_le_one (div_nonneg (rho_pos J).le (by norm_num)) (by linarith [rho_lt hJ]) h

variable {η} {lo hi : ℝ}

theorem CylinderBounds.slice (h : CylinderBounds η lo hi) (hJ : 0 < J) (hA : 0 ≤ A) (s : ℕ) :
    Slice (intensity η J A) s (shallow J A s) (rateAt J A s) (atom J A lo s) := by
  refine ⟨low_mass η hJ hA s, shell_mass η J hA s,
    mul_nonneg (rate_nonneg hA s) (div_nonneg h.lo_pos.le (by positivity)), ?_⟩
  intro x hx
  rw [atom, intensity_at η J A s x hx, level_eq]
  exact mul_le_mul_of_nonneg_left (h.lower s x hx) (rate_nonneg hA s)

omit [IsProbabilityMeasure η] in
theorem CylinderBounds.intensity_upper (h : CylinderBounds η lo hi) (J : ℝ) (hA : 0 ≤ A)
    (x : H) : intensity η J A x ≤ hi / rho 5 J * A * P J x := by
  cases he : depth x with
  | zero =>
    rw [intensity_zero η J A x he]
    exact mul_nonneg (mul_nonneg (div_nonneg h.hi_pos.le (rho_pos J).le) hA) (P_pos J x).le
  | succ s =>
    rw [← atom_eq J A hi s he, intensity_at η J A s x he, level_eq, atom]
    exact mul_le_mul_of_nonneg_left (h.upper s x he) (rate_nonneg hA s)

/-! ## Uniform two-sided bounds for the atoms -/

def upperConstant (J hi : ℝ) := max 1 (hi / rho 5 J)

lemma upperConstant_pos (J hi : ℝ) : 0 < upperConstant J hi := lt_max_of_lt_left one_pos

theorem CylinderBounds.law_upper (h : CylinderBounds η lo hi) (hJ : 0 < J)
    (hA : 1 ≤ A) (x : H) : law η J A x ≤ upperConstant J hi * A * P J x := by
  have hA' := zero_le_one.trans hA
  by_cases hx : depth x = 0
  · have hm := law_mass η hJ hA'
    have hu := hm.total.summable.le_tsum x (fun y _ => hm.nonneg y)
    rw [hm.total.tsum_eq] at hu
    rw [P, hx, pow_zero, mul_one]
    exact hu.trans (one_le_mul_of_one_le_of_one_le (le_max_left ..) hA)
  refine compound_upper (intensity_mass η hJ hA')
    (mul_nonneg (mul_nonneg (upperConstant_pos J hi).le hA') (P_pos J x).le)
    x (Nat.pos_of_ne_zero hx) ?_
  intro y hy
  exact (h.intensity_upper J hA' y).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_max_right ..) hA') (P_anti hJ hy)
    (P_pos J y).le (mul_nonneg (upperConstant_pos J hi).le hA'))

theorem exists_cutoff (hJ : 0 < J) (hA : 1 ≤ A) :
    ∃ s : ℕ, rho 5 J ≤ rateAt J A s ∧ rateAt J A s ≤ 1 := by
  have ht : Tendsto (rateAt J A) atTop (𝓝 0) := by
    simpa [rateAt] using (tendsto_pow_atTop_nhds_zero_of_lt_one (rho_pos J).le
      (rho_lt hJ)).const_mul A
  have hex : ∃ s, rateAt J A s ≤ 1 := (ht.eventually (ge_mem_nhds one_pos)).exists
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => simpa [rateAt] using (rho_lt hJ).le.trans hA
  | succ k =>
    have hk := lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by omega))
    rw [rateAt, pow_succ, ← mul_assoc]
    exact le_mul_of_one_le_left (rho_pos J).le hk.le

lemma rho_exponent (hJ : 0 < J) : rho 5 J ^ (J/2) = (5:ℝ)⁻¹ := by
  rw [Real.rpow_def_of_pos (rho_pos _), rho, Real.log_exp, step]
  push_cast
  rw [show -(2 * Real.log 5 / J) * (J / 2) = -Real.log 5 by field_simp,
    Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 5)]

lemma cutoff_bound (hJ : 0 < J) (hA : 1 ≤ A) (s : ℕ)
    (hs : rho 5 J ≤ rateAt J A s) : A^(-(J/2)) ≤ 5/(5:ℝ)^s := by
  have hA' := zero_lt_one.trans_le hA
  have hr := rho_pos J
  have hx : A⁻¹ ≤ rho 5 J ^ s / rho 5 J := by
    rw [inv_le_iff_one_le_mul₀ hA', mul_comm _ A, ← mul_div_assoc, one_le_div hr]
    exact hs
  rw [Real.rpow_neg hA'.le, ← Real.inv_rpow hA'.le]
  refine (Real.rpow_le_rpow (inv_nonneg.mpr hA'.le) hx (by positivity : 0 ≤ J/2)).trans_eq ?_
  rw [Real.div_rpow (pow_nonneg hr.le _) hr.le, ← Real.rpow_natCast_mul hr.le,
    mul_comm (s:ℝ), Real.rpow_mul_natCast hr.le, rho_exponent hJ, inv_pow]
  ring

def lowerConstant (J lo : ℝ) :=
  rexp (-(1-rho 5 J)⁻¹) * min (lo / rho 5 J) (rho 5 J ^ 2 * lo / 50)

lemma lowerConstant_pos (J : ℝ) (hl : 0 < lo) : 0 < lowerConstant J lo := by
  have hr := rho_pos J
  unfold lowerConstant
  positivity

lemma shallow_exp (hJ : 0 < J) {s : ℕ} (hs : rateAt J A s ≤ 1) :
    rexp (-(1-rho 5 J)⁻¹) ≤ rexp (shallow J A s - total J A) := by
  rw [Real.exp_le_exp, shallow]
  have hm := mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr (rho_lt hJ).le)) hs
  linarith

lemma high_depth_lower (hJ : 0 < J) (hA : 1 ≤ A) (hl : 0 < lo)
    (x : H) (s : ℕ) (hs : rateAt J A s ≤ 1) (hx : depth x = s+1) :
    lowerConstant J lo * A^(-(J/2)) * P J x ≤
      rexp (shallow J A s - total J A) * atom J A lo s := by
  have h1 : A^(-(J/2)) ≤ A :=
    (Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)).trans hA
  have hpos := rho_pos J
  rw [lowerConstant, atom_eq J A lo s hx, ← mul_assoc, ← mul_assoc]
  gcongr
  · exact (P_pos J x).le
  · exact Real.exp_le_exp.mp (shallow_exp hJ hs)
  · exact min_le_left _ _

lemma low_depth_lower (hJ : 0 < J) (hA : 1 ≤ A) (hl : 0 < lo)
    (x : H) (s : ℕ) (hs : rho 5 J ≤ rateAt J A s) (hs' : rateAt J A s ≤ 1) :
    lowerConstant J lo * A^(-(J/2)) * P J x ≤
      rexp (shallow J A s - total J A) * (rateAt J A s * atom J A lo s / 2) := by
  have hr := rho_pos J
  have hA' := zero_lt_one.trans_le hA
  have hP := P_pos J x
  have hb := cutoff_bound hJ hA s hs
  have hc := lowerConstant_pos J hl
  calc
    _ ≤ lowerConstant J lo * (5/(5:ℝ)^s) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb hc.le) (P_le_one hJ x) hP.le (by positivity)
    _ ≤ rexp (shallow J A s - total J A) * (rho 5 J ^ 2 * lo / 50) * (5/(5:ℝ)^s) * 1 := by
      unfold lowerConstant
      gcongr
      · exact Real.exp_le_exp.mp (shallow_exp hJ hs')
      · exact min_le_right _ _
    _ = rexp (shallow J A s - total J A) *
        (rho 5 J * (rho 5 J * (lo / (5:ℝ)^(s+1))) / 2) := by
      rw [pow_succ]
      ring
    _ ≤ _ := by
      rw [atom]
      gcongr
      exact rate_nonneg hA'.le _

theorem CylinderBounds.law_lower (h : CylinderBounds η lo hi) (hJ : 0 < J)
    (hA : 1 ≤ A) (x : H) :
    lowerConstant J lo * A^(-(J/2)) * P J x ≤ law η J A x := by
  obtain ⟨s,hs,hs'⟩ := exists_cutoff hJ hA
  have hA' := zero_le_one.trans hA
  have hm := intensity_mass η hJ hA'
  by_cases hx : depth x ≤ s
  · exact (low_depth_lower hJ hA h.lo_pos x s hs hs').trans
      (compound_lower_two hm (h.slice hJ hA' s) x hx)
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show depth x ≠ 0 by omega)
  have hr' : rateAt J A r ≤ 1 := le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (rho_pos J).le
      (rho_lt hJ).le (by omega : s ≤ r)) hA') hs'
  exact (high_depth_lower hJ hA h.lo_pos x r hr' hr).trans
    (compound_lower_one hm (h.slice hJ hA' r) x hr)

theorem CylinderBounds.law_positive (h : CylinderBounds η lo hi) (hJ : 0 < J)
    (hA : 1 ≤ A) (x : H) : 0 < law η J A x :=
  lt_of_lt_of_le (mul_pos (mul_pos (lowerConstant_pos J h.lo_pos)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _)) (P_pos J x)) (h.law_lower hJ hA x)

/-! ## The weighted convolution estimate -/

theorem CylinderBounds.summable_P (h : CylinderBounds η lo hi) (hJ : 0 < J) :
    Summable (P J) := by
  have hm := (law_mass η hJ (show (0:ℝ) ≤ 1 by norm_num)).total.summable
  refine Summable.of_nonneg_of_le (fun x => (P_pos J x).le) ?_
    (hm.mul_left (lowerConstant J lo)⁻¹)
  intro x
  rw [le_inv_mul_iff₀ (lowerConstant_pos J h.lo_pos)]
  simpa using h.law_lower hJ (le_refl 1) x

def size (J : ℝ) := ∑' x, P J x

theorem P_mass (hp : Summable (P J)) : Mass (P J) (size J) :=
  ⟨fun x => (P_pos J x).le, hp.hasSum⟩

lemma size_pos (hp : Summable (P J)) : 0 < size J :=
  (P_pos J 0).trans_le (hp.le_tsum 0 (fun x _ => (P_pos J x).le))

theorem conv_P (hJ : 0 < J) (hp : Summable (P J)) (x : H) :
    conv (P J) (P J) x ≤ 2 * size J * P J x := by
  have hm := P_mass hp
  have hu := (hm.total.mul_right (P J x)).add ((hm.reverse x).total.mul_right (P J x))
  rw [two_mul, add_mul]
  refine hasSum_le ?_ (conv_summable hm hm x).hasSum hu
  intro y
  by_cases hy : depth x ≤ depth y
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (P_anti hJ hy) (P_pos J (x-y)).le).trans
      (le_add_of_nonneg_left (mul_nonneg (P_pos J y).le (P_pos J x).le))
  have he : depth x ≤ depth (x-y) := (depth_sub_of_lt (lt_of_not_ge hy)).symm.le
  exact (mul_le_mul_of_nonneg_left (P_anti hJ he) (P_pos J y).le).trans
    (le_add_of_nonneg_right (mul_nonneg (P_pos J (x-y)).le (P_pos J x).le))

/- Cylinder estimates follow directly from comparison of η with the uniform unit law. -/
omit [IsProbabilityMeasure η] in
theorem cylinderBounds_of_comparison {ω : Measure Units₅} (hl : 0 < lo) (hu : 0 < hi)
    (hw : ∀ (s : ℕ) (x : H), depth x = s+1 →
      ω.real {u | jump s u = x} = (5/4) / (5:ℝ)^(s+1))
    (hc : ∀ t : Set Units₅, MeasurableSet t →
      lo * ω.real t ≤ η.real t ∧ η.real t ≤ hi * ω.real t) :
    CylinderBounds η (lo * (5/4)) (hi * (5/4)) := by
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · intro s x hx
    have he := (hc (jump s ⁻¹' {x}) ((jump_measurable s) (measurableSet_singleton _))).1
    rw [mul_div_assoc, ← hw s x hx]
    exact he
  · intro s x hx
    have he := (hc (jump s ⁻¹' {x}) ((jump_measurable s) (measurableSet_singleton _))).2
    rw [mul_div_assoc, ← hw s x hx]
    exact he

#print axioms jump_depth
#print axioms law_mass
#print axioms law_transform
#print axioms CylinderBounds.slice
#print axioms CylinderBounds.law_upper
#print axioms CylinderBounds.law_lower
#print axioms CylinderBounds.summable_P
#print axioms conv_P
#print axioms cylinderBounds_of_comparison
end PoissonLaw
