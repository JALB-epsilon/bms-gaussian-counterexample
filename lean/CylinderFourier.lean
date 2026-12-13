import WeightedPerturbation
/-! # Finite Fourier resolution of 5-adic cylinders -/
open Set Real Complex Filter MeasureTheory
open AbsoluteMoment.Atomic FiveConvolution PoissonLaw WeightedPerturbation
open scoped Topology ComplexConjugate
noncomputable section
namespace CylinderFourier
local notation "H" => FiveResidue

def root (s : ℕ) (j : Fin (5^s)) : H :=
  ⟨(j.val:ℝ) / (5:ℝ)^s,
    ⟨s,j.val, by rw [mul_div_cancel₀ _ (by positivity), Int.cast_natCast]⟩,
    by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast j.isLt)⟩

lemma root_rep (s : ℕ) (j : Fin (5^s)) : fiveRep (root s j) = (j.val:ℝ)/(5:ℝ)^s := rfl

theorem root_injective (s : ℕ) : Function.Injective (root s) := by
  intro i j h
  have he := congrArg fiveRep h
  rw [root_rep, root_rep, div_left_inj' (by positivity)] at he
  apply Fin.ext
  exact_mod_cast he

theorem root_depth_le (s : ℕ) (j : Fin (5^s)) : depth (root s j) ≤ s :=
  (depth_le _ _).mpr ⟨j.val, by
    rw [root_rep, mul_div_cancel₀ _ (by positivity), Int.cast_natCast]⟩

lemma character_mul (q p : ℤ) (x : H) :
    character q x * character p x = character (q+p) x := by
  rw [character, character, character, phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma character_conj (q : ℤ) (x : H) : conj (character q x) = character (-q) x := by
  simp [character, phase, ← Complex.exp_conj, map_ofNat]

lemma character_periodic (q p : ℤ) (x : H) (s : ℕ) (hx : depth x ≤ s) :
    character (q + 5^s * p) x = character q x := by
  obtain ⟨k,hk⟩ := (depth_le _ _).mp hx
  rw [← character_mul]
  have h : character (5^s*p) x = 1 := by
    rw [character, phase]
    convert Complex.exp_int_mul_two_pi_mul_I (p*k) using 2
    rw [Int.cast_mul p k, ← Complex.ofReal_intCast k, ← hk]
    push_cast
    ring
  rw [h, mul_one]

def generator (s : ℕ) (q : ℤ) := cexp (↑(2*π*q/(5:ℝ)^s : ℝ) * I)

lemma character_root (s : ℕ) (q : ℤ) (j : Fin (5^s)) :
    character q (root s j) = generator s q ^ j.val := by
  rw [character, phase, root_rep, generator, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma generator_pow (s : ℕ) (q : ℤ) : generator s q ^ (5^s:ℕ) = 1 := by
  rw [generator, ← Complex.exp_nat_mul]
  convert Complex.exp_int_mul_two_pi_mul_I q using 2
  push_cast
  field_simp

lemma generator_eq (s : ℕ) (q : ℤ) : generator s q = 1 ↔ (5:ℤ)^s ∣ q := by
  rw [generator, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n, ?_⟩
    have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast at h
    field_simp [Complex.I_ne_zero] at h
    exact_mod_cast h
  rintro ⟨n,rfl⟩
  refine ⟨n,?_⟩
  push_cast
  field_simp

theorem orthogonality (s : ℕ) (q : ℤ) :
    (↑((5:ℝ)^s):ℂ)⁻¹ * (∑ j : Fin (5^s), character q (root s j)) =
      if (5:ℤ)^s ∣ q then 1 else 0 := by
  simp_rw [character_root]
  split
  next h =>
    rw [(generator_eq s q).mpr h]
    simp
  next h =>
    rw [Fin.sum_univ_eq_sum_range (fun j => generator s q ^ j),
      geom_sum_eq (mt (generator_eq s q).mp h), generator_pow, sub_self, zero_div, mul_zero]

def project (s : ℕ) (a : ℤ) (f : Row) (x : H) : ℂ :=
  (↑((5:ℝ)^s):ℂ)⁻¹ * ∑ j : Fin (5^s), character (-a) (root s j) * f (x - root s j)

lemma project_conj (s : ℕ) (a : ℤ) {f : Row} (hf : RealRow f) (x : H) :
    conj (project s a f x) = project s (-a) f x := by
  rw [project, project, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, character_conj, hf]

lemma project_summand {f : Row} (hf : Summable (fun x => ‖f x‖)) (q a : ℤ) (y : H) :
    Summable (fun x => character q x * (character (-a) y * f (x-y))) := by
  have hs : Summable (fun x => ‖f (x-y)‖) := (Equiv.subRight y).summable_iff.mpr hf
  refine hs.of_norm_bounded ?_
  intro x
  rw [norm_mul, norm_mul, character_norm, character_norm, one_mul, one_mul]

lemma project_factor (f : Row) (q a : ℤ) (y : H) :
    (∑' x, character q x * (character (-a) y * f (x-y))) =
      character (q-a) y * fourier f q := by
  rw [← (Equiv.addLeft y).tsum_eq, WeightedPerturbation.fourier, ← tsum_mul_left,
    sub_eq_add_neg q a, ← character_mul]
  refine tsum_congr fun x => ?_
  rw [show (Equiv.addLeft y) x = y+x from rfl, character_add, add_sub_cancel_left]
  ring

theorem fourier_project (s : ℕ) (a : ℤ) {f : Row}
    (hf : Summable (fun x => ‖f x‖)) (q : ℤ) :
    fourier (project s a f) q =
      if (5:ℤ)^s ∣ q-a then fourier f q else 0 := by
  unfold WeightedPerturbation.fourier project
  have he (x : H) : character q x * ((↑((5:ℝ)^s):ℂ)⁻¹ *
      ∑ j : Fin (5^s), character (-a) (root s j) * f (x - root s j)) =
      (↑((5:ℝ)^s):ℂ)⁻¹ * ∑ j : Fin (5^s),
        character q x * (character (-a) (root s j) * f (x - root s j)) := by
    rw [mul_left_comm, Finset.mul_sum _ _ (character q x)]
  simp_rw [he]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ => project_summand hf q a (root s j))]
  simp_rw [project_factor]
  rw [← Finset.sum_mul, ← mul_assoc, orthogonality]
  split <;> simp [WeightedPerturbation.fourier]

lemma project_bound (s : ℕ) (a : ℤ) (f : Row) (x : H) :
    ‖project s a f x‖ ≤ ((5:ℝ)^s)⁻¹ * ∑ j : Fin (5^s), ‖f (x - root s j)‖ := by
  rw [project, norm_mul, norm_inv, Complex.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, character_norm, one_mul, le_refl]

theorem project_low (s : ℕ) (a : ℤ) {f : Row}
    (hf : Summable (fun x => ‖f x‖)) (x : H) :
    ‖project s a f x‖ ≤ ((5:ℝ)^s)⁻¹ * ∑' y, ‖f y‖ := by
  refine (project_bound s a f x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans (le_of_eq (show _ = ∑' j : Fin (5^s), ‖f (x - root s j)‖ by rw [tsum_fintype])) ?_
  exact Summable.tsum_le_tsum_of_inj (fun j => x - root s j)
    ((Equiv.subLeft x).injective.comp (root_injective s))
    (fun _ _ => norm_nonneg _) (fun _ => le_rfl) Summable.of_finite hf

theorem project_high (s : ℕ) (a : ℤ) {f : Row} {C : ℝ}
    (x : H) (hx : s < depth x) (hf : ∀ y, depth y = depth x → ‖f y‖ ≤ C) :
    ‖project s a f x‖ ≤ C := by
  refine (project_bound s a f x).trans ?_
  have hu : (∑ j : Fin (5^s), ‖f (x-root s j)‖) ≤ ∑ _ : Fin (5^s), C :=
    Finset.sum_le_sum fun j _ => hf _ (depth_sub_of_lt ((root_depth_le s j).trans_lt hx))
  refine (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ ((5:ℝ)^s)⁻¹)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]

/-! ## Removing the jumps on which a class is trivial -/

open AtomicMellin (Units₅ Sites padicZ rho)
open scoped AtomicMellin
open ReturnBridge (rho_pos rho_lt)

variable (η : Measure Units₅) [IsProbabilityMeasure η]
variable {J : ℝ}

def deep (J : ℝ) (g : ℕ) : H → ℝ :=
  fun x => intensity η J 1 x - low g (intensity η J 1) x

def tailSize (J : ℝ) (g : ℕ) := rho 5 J ^ g * (1 - rho 5 J)⁻¹

def tailRow (J : ℝ) (g : ℕ) : Row :=
  fun x => ↑(tailSize J g * delta x - deep η J g x : ℝ)

lemma tailSize_pos (hJ : 0 < J) (g : ℕ) : 0 < tailSize J g :=
  mul_pos (pow_pos (rho_pos J) _) (inv_pos.mpr (sub_pos.mpr (rho_lt hJ)))

lemma deep_mass (hJ : 0 < J) (g : ℕ) : Mass (deep η J g) (tailSize J g) := by
  have hi := intensity_mass η hJ (show (0:ℝ) ≤ 1 by norm_num)
  have hm := low_mass η hJ (show (0:ℝ) ≤ 1 by norm_num) g
  refine ⟨fun x => sub_nonneg.mpr ?_, ?_⟩
  · unfold low
    split
    · exact le_rfl
    exact hi.nonneg x
  rw [show tailSize J g = total J 1 - shallow J 1 g by simp [tailSize, shallow, rateAt]]
  exact hi.total.sub hm.total

lemma tail_norm (hJ : 0 < J) (g : ℕ) :
    HasSum (fun x => tailSize J g * delta x + deep η J g x) (2*tailSize J g) := by
  simpa only [mul_one, two_mul] using (delta_mass.total.mul_left (tailSize J g)).add
    (deep_mass η hJ g).total

lemma tail_dom (hJ : 0 < J) (g : ℕ) (x : H) :
    ‖tailRow η J g x‖ ≤ tailSize J g * delta x + deep η J g x := by
  rw [tailRow, Complex.norm_real, Real.norm_eq_abs]
  have h0 := mul_nonneg (tailSize_pos hJ g).le (delta_mass.nonneg x)
  have h1 := (deep_mass η hJ g).nonneg x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tail_summable (hJ : 0 < J) (g : ℕ) : Summable (fun x => ‖tailRow η J g x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (tail_dom η hJ g) (tail_norm η hJ g).summable

lemma transform_hasSum {f : H → ℝ} {b : ℝ} (hf : Mass f b) (q : ℤ) :
    HasSum (fun x => character q x * (f x : ℂ)) (transform f q) := by
  refine Summable.hasSum (hf.total.summable.of_norm_bounded ?_)
  intro x
  rw [norm_mul, character_norm, one_mul, Complex.norm_of_nonneg (hf.nonneg x)]

theorem transform_low (hJ : 0 < J) (g : ℕ) (m : ℤ) :
    transform (low g (intensity η J 1)) (5^g*m) = ↑(shallow J 1 g) := by
  have hl := low_mass η hJ (show (0:ℝ) ≤ 1 by norm_num) g
  refine (transform_hasSum hl _).unique ?_
  refine (Complex.hasSum_ofReal.mpr hl.total).congr_fun ?_
  intro x
  by_cases hx : depth x ≤ g
  · have he := character_periodic 0 m x g hx
    rw [zero_add] at he
    rw [he]
    simp [character,phase]
  simp [low, hx]

theorem fourier_tail (hJ : 0 < J) (g : ℕ) (m : Sites 5) :
    fourier (tailRow η J g) (5^g * m.val) =
      (↑(rho 5 J ^ g) : ℂ) * padicZ η J m := by
  let q := 5^g * m.val
  have hd := (transform_hasSum delta_mass q).mul_left (tailSize J g : ℂ)
  have hi := transform_hasSum (intensity_mass η hJ (show (0:ℝ) ≤ 1 by norm_num)) q
  have hl := transform_hasSum (low_mass η hJ (show (0:ℝ) ≤ 1 by norm_num) g) q
  have he : fourier (tailRow η J g) q =
      (tailSize J g : ℂ) * transform delta q -
        (transform (intensity η J 1) q - transform (low g (intensity η J 1)) q) := by
    refine ((hd.sub (hi.sub hl)).congr_fun ?_).tsum_eq
    intro x
    rw [tailRow, deep]
    push_cast
    ring
  have hz := expo_unit η hJ (show (0:ℝ) ≤ 1 by norm_num) g m
  rw [expo, Complex.ofReal_one, one_mul] at hz
  change fourier (tailRow η J g) q = _
  rw [he, transform_delta, mul_one, transform_low η hJ g m.val,
    show tailSize J g = total J 1 - shallow J 1 g by simp [tailSize, shallow, rateAt],
    Complex.ofReal_sub]
  dsimp only [q]
  linear_combination -hz

/-! ## A class of valuation g and unit depth s -/

def resolved (J : ℝ) (g s : ℕ) (a : Sites 5) :=
  project (g+s) (5^g * a.val) (tailRow η J g)

def penalty (J : ℝ) (s : ℕ) := (rho 5 J ^ s)⁻¹

def factor (J hi : ℝ) := 2 * (1-rho 5 J)⁻¹ + hi/rho 5 J

lemma penalty_ge_one (hJ : 0 < J) (s : ℕ) : 1 ≤ penalty J s :=
  one_le_inv₀ (pow_pos (rho_pos J) s) |>.mpr (pow_le_one₀ (rho_pos J).le (rho_lt hJ).le)

lemma factor_pos (hJ : 0 < J) {hi : ℝ} (hh : 0 < hi) : 0 < factor J hi :=
  add_pos (mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr (rho_lt hJ))))
    (div_pos hh (rho_pos J))

lemma resolved_low (hJ : 0 < J) (g s : ℕ) (a : Sites 5) (x : H)
    (hx : depth x ≤ g+s) :
    ‖resolved η J g s a x‖ ≤ 2*(1-rho 5 J)⁻¹ * penalty J s * P J x := by
  have hu := (tail_summable η hJ g).tsum_le_tsum (tail_dom η hJ g)
    (tail_norm η hJ g).summable
  rw [(tail_norm η hJ g).tsum_eq] at hu
  refine (project_low _ _ (tail_summable η hJ g) x).trans
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_)
  have hr := rho_pos J
  have hr' := sub_pos.mpr (rho_lt hJ)
  have hs : (rho 5 J / 5)^(g+s) ≤ P J x :=
    pow_le_pow_of_le_one (by positivity) (by linarith) hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by unfold penalty; positivity))
  rw [tailSize, penalty, div_pow, pow_add (rho 5 J)]
  exact le_of_eq (by field_simp)

variable {η} {lo hi : ℝ}

theorem resolved_bound (hc : CylinderBounds η lo hi) (hJ : 0 < J)
    (g s : ℕ) (a : Sites 5) :
    Dominated J (factor J hi * penalty J s) (resolved η J g s a) := by
  intro x
  have hp := (zero_le_one.trans (penalty_ge_one hJ s))
  have h₁ := div_nonneg hc.hi_pos.le (rho_pos J).le
  have h₂ : 0 ≤ 2*(1-rho 5 J)⁻¹ := mul_nonneg (by norm_num)
    (inv_nonneg.mpr (sub_nonneg.mpr (rho_lt hJ).le))
  rcases le_or_gt (depth x) (g+s) with hx|hx
  · exact (resolved_low η hJ g s a x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₁) hp) (P_pos J x).le)
  refine project_high _ _ x hx ?_
  intro y hy
  have hy' : y ≠ 0 := by rintro rfl; rw [depth_zero] at hy; omega
  have hno : ¬depth y ≤ g := by omega
  rw [tailRow, delta, if_neg hy', mul_zero, zero_sub, deep, low, if_neg hno, sub_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg ((intensity_mass η hJ (by norm_num : (0:ℝ) ≤ 1)).nonneg _)]
  have hu := hc.intensity_upper J (by norm_num : (0:ℝ) ≤ 1) y
  rw [mul_one, show P J y = P J x by rw [P, P, hy]] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left h₂).trans (le_mul_of_one_le_right
      (factor_pos hJ hc.hi_pos).le (penalty_ge_one hJ s))) (P_pos J x).le)

omit [IsProbabilityMeasure η] in
lemma resolved_conj (η : Measure Units₅) (J : ℝ) (g s : ℕ) (a : Sites 5) (x : H) :
    conj (resolved η J g s a x) =
    resolved η J g s (AtomicMellin.reflect 5 a) x := by
  rw [resolved, resolved, project_conj _ _ (f := tailRow η J g) (fun _ => Complex.conj_ofReal _)]
  simp [AtomicMellin.reflect]

lemma site_depth {n : ℤ} (hn : ¬ 5 ∣ n) {g k : ℕ}
    (h : (5:ℤ)^k ∣ 5^g*n) : k ≤ g := by
  by_contra! hkg
  have hh := dvd_trans (pow_dvd_pow (5:ℤ) hkg) h
  rw [pow_succ] at hh
  exact hn ((mul_dvd_mul_iff_left (by positivity : (5:ℤ)^g ≠ 0)).mp hh)

lemma class_iff (g s k : ℕ) (hs : 0 < s) (a m : Sites 5) :
    (5:ℤ)^(g+s) ∣ 5^k * m.val - 5^g * a.val ↔
      k = g ∧ (5:ℤ)^s ∣ m.val - a.val := by
  constructor
  · intro hd
    have h₁ : g ≤ k := site_depth m.property
      ((dvd_sub_left (dvd_mul_right ((5:ℤ)^g) a.val)).mp
        ((pow_dvd_pow (5:ℤ) (show g ≤ g+s by omega)).trans hd))
    have h₂ : k ≤ g := by
      by_contra! hkg
      have hd₁ := (pow_dvd_pow (5:ℤ) (by omega : g+1 ≤ g+s)).trans hd
      have hd₂ := (pow_dvd_pow (5:ℤ) hkg).trans (dvd_mul_right _ m.val)
      have hh := site_depth a.property ((dvd_sub_right hd₂).mp hd₁)
      omega
    obtain rfl := le_antisymm h₂ h₁
    rw [pow_add, ← mul_sub, mul_dvd_mul_iff_left (by positivity : (5:ℤ)^k ≠ 0)] at hd
    exact ⟨rfl,hd⟩
  rintro ⟨rfl,hd⟩
  rw [pow_add, ← mul_sub]
  exact mul_dvd_mul_left _ hd

variable (η)

theorem resolved_zero (hJ : 0 < J) (g s : ℕ) (hs : 0 < s) (a : Sites 5) :
    fourier (resolved η J g s a) 0 = 0 := by
  rw [resolved, fourier_project _ _ (tail_summable η hJ g), zero_sub]
  simp only [dvd_neg]
  exact if_neg (fun h => Nat.not_le.mpr (by omega : g < g+s) (site_depth a.property h))

theorem resolved_fourier (hJ : 0 < J) (g s k : ℕ) (hs : 0 < s) (a m : Sites 5) :
    fourier (resolved η J g s a) (5^k*m.val) =
      if k = g ∧ (5:ℤ)^s ∣ m.val - a.val
      then (↑(rho 5 J ^ k) : ℂ) * padicZ η J m else 0 := by
  rw [resolved, fourier_project _ _ (tail_summable η hJ g)]
  simp only [class_iff g s k hs a m]
  split
  next h => rw [h.1, fourier_tail η hJ]
  rfl

#print axioms orthogonality
#print axioms fourier_project
#print axioms fourier_tail
#print axioms resolved_bound
#print axioms resolved_conj
#print axioms resolved_zero
#print axioms resolved_fourier
end CylinderFourier
