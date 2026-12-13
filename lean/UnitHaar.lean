import CylinderFourier
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

open Set Real Complex Filter MeasureTheory Metric
open AbsoluteMoment.Atomic FiveConvolution PoissonLaw WeightedPerturbation CylinderFourier
open AtomicMellin (Units₅ Sites padicZ rho step step_pos reflect representative)
open scoped AtomicMellin Padic Topology ComplexConjugate
noncomputable section
namespace UnitHaar
local notation "H" => FiveResidue
def whole : TopologicalSpace.PositiveCompacts Units₅ :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

def omega : Measure Units₅ := Measure.haarMeasure whole

instance : IsProbabilityMeasure omega := ⟨Measure.haarMeasure_self (K₀ := whole)⟩
instance : omega.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure _

abbrev Residue (n : ℕ) := ZMod (5 ^ (n+1))

def proj (n : ℕ) (u : Units₅) : Residue n := PadicInt.toZModPow (n+1) u.val

lemma proj_measurable (n : ℕ) {E : Type*} [MeasurableSpace E] (F : Residue n → E) :
    Measurable (fun u => F (proj n u)) := by
  have he (u : Units₅) : proj n u = (representative n u : Residue n) := by
    rw [representative, Int.cast_natCast, ZMod.natCast_zmod_val]; rfl
  simp_rw [he]
  exact (measurable_of_countable (fun k : ℤ => F (k : Residue n))).comp
    (AtomicMellin.representative_measurable n)


lemma proj_primitive (n : ℕ) (u : Units₅) : ¬ 5 ∣ (proj n u).val := by
  intro h
  apply representative_unit n u
  change (5:ℤ) ∣ ((proj n u).val:ℤ)
  exact_mod_cast h

lemma proj_unit (n : ℕ) (u : Units₅) : IsUnit (proj n u) :=
  u.isUnit.map (PadicInt.toZModPow (n+1))

lemma proj_mul (n : ℕ) (u v : Units₅) : proj n (u*v) = proj n u * proj n v := by
  rw [proj, proj, proj, Units.val_mul, map_mul]

lemma primitive_lift {n : ℕ} (x : Residue n) (h : ¬ 5 ∣ x.val) :
    ∃ u : Units₅, proj n u = x := by
  have hu : IsUnit (x.val : ℤ_[5]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (Nat.prime_five.coprime_iff_not_dvd.mpr h))
  obtain ⟨u,he⟩ := hu
  exact ⟨u, by rw [proj, he, map_natCast, ZMod.natCast_zmod_val]⟩

lemma multiple_mul {n : ℕ} (x y : Residue n) (hx : 5 ∣ x.val) : 5 ∣ (x*y).val := by
  let p := ZMod.castHom (dvd_pow_self 5 (Nat.succ_ne_zero n)) (ZMod 5)
  have he (u : Residue n) : p u = 0 ↔ 5 ∣ u.val := by
    rw [show p u = (u.val : ZMod 5) by rw [ZMod.castHom_apply, ZMod.cast_eq_val],
      ZMod.natCast_eq_zero_iff]
  exact (he _).mp (by rw [map_mul, (he _).mpr hx, zero_mul])

lemma proj_integrable (n : ℕ) (F : Residue n → ℂ) :
    Integrable (fun u => F (proj n u)) omega := by
  obtain ⟨C,hC⟩ := (finite_range (fun x => ‖F x‖)).bddAbove
  exact Integrable.of_bound (proj_measurable n F).aestronglyMeasurable C
    (Eventually.of_forall (fun u => hC (mem_range_self (proj n u))))

def timesFive (n : ℕ) (i : Fin (5^n)) : Residue n := ↑(5 * i.val : ℕ)

lemma timesFive_val (n : ℕ) (i : Fin (5^n)) : (timesFive n i).val = 5 * i.val := by
  rw [timesFive, ZMod.val_natCast_of_lt]
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_left i.isLt (by decide)

def mask (n : ℕ) (F : Residue n → ℂ) (x : Residue n) :=
  if 5 ∣ x.val then 0 else F x

lemma sum_mask (n : ℕ) (F : Residue n → ℂ) :
    (∑ x, mask n F x) =
    (∑ x, F x) - ∑ i : Fin (5^n), F (timesFive n i) := by
  have he : (∑ i : Fin (5^n), F (timesFive n i)) =
      ∑ x : Residue n with 5 ∣ x.val, F x := by
    refine Finset.sum_bij (fun i _ => timesFive n i) ?_ ?_ ?_ (by intros; rfl)
    · intro i _
      simp [timesFive_val]
    · intro i _ j _ h
      have h' := congrArg ZMod.val h
      rw [timesFive_val, timesFive_val] at h'
      exact Fin.ext (by omega)
    intro x hx
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hx).2
    have hlt := ZMod.val_lt x
    have hlt' := hlt.trans_eq (pow_succ' 5 n)
    let i : Fin (5^n) := ⟨k, by omega⟩
    refine ⟨i,Finset.mem_univ _,?_⟩
    change timesFive n i = x
    rw [timesFive, show i.val = k from rfl, ← hk, ZMod.natCast_zmod_val]
  rw [he, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold mask
  split <;> simp

lemma mask_integral (n : ℕ) (F : Residue n → ℂ) (x : Residue n) :
    (∫ u, mask n F (x*proj n u) ∂omega) =
    mask n (fun _ => ∫ u, F (proj n u) ∂omega) x := by
  by_cases hx : 5 ∣ x.val
  · simp [mask, multiple_mul x _ hx, hx]
  obtain ⟨v,rfl⟩ := primitive_lift x hx
  simp_rw [← proj_mul]
  rw [integral_mul_left_eq_self (fun u => mask n F (proj n u)) v]
  simp [mask,proj_primitive]

/-- Exact normalized summation on the primitive residues at each finite depth. -/
theorem unit_integral (n : ℕ) (F : Residue n → ℂ) :
    (4*(5:ℂ)^n) * (∫ u, F (proj n u) ∂omega) =
    (∑ x, F x) - ∑ i : Fin (5^n), F (timesFive n i) := by
  have hs (u : Units₅) :
      (∑ x : Residue n, mask n F (x*proj n u)) = ∑ x, mask n F x := by
    let a := (proj_unit n u).unit
    exact Equiv.sum_comp a.mulRight (mask n F)
  rw [← sum_mask]
  calc
    _ = ∑ x, mask n (fun _ => ∫ u, F (proj n u) ∂omega) x := by
      rw [sum_mask, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
        ZMod.card, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    _ = ∫ u, ∑ x : Residue n, mask n F (x*proj n u) ∂omega := by
      rw [integral_finset_sum (f := fun x u => mask n F (x*proj n u)) _ (fun x _ => proj_integrable n (fun y => mask n F (x*y)))]
      exact Finset.sum_congr rfl fun x _ => (mask_integral n F x).symm
    _ = _ := by simp [hs]

lemma proj_continuous (n : ℕ) {E : Type*} [TopologicalSpace E] (F : Residue n → E) :
    Continuous (fun u => F (proj n u)) := by
  have hc : Continuous (fun x : ℤ_[5] => F (PadicInt.toZModPow (n+1) x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    refine (continuousAt_const (y := F (PadicInt.toZModPow (n+1) x))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x (show 0 < (5:ℝ) ^ (-((n+1:ℕ):ℤ)) by positivity)] with y hy
    have he : PadicInt.toZModPow (n+1) y = PadicInt.toZModPow (n+1) x := by
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
      exact (mem_ball.mp hy).le
    simp only [he]
  exact hc.comp Units.continuous_val

lemma proj_mass (n : ℕ) (x : Residue n) (hx : ¬ 5 ∣ x.val) :
    omega.real {u | proj n u = x} = (5/4)/(5:ℝ)^(n+1) := by
  let F : Residue n → ℂ := fun y => if y = x then 1 else 0
  have hs := unit_integral n F
  have hF : (∑ y, F y) = 1 := by simp [F]
  have hz (i : Fin (5^n)) : F (timesFive n i) = 0 := by
    have hne : timesFive n i ≠ x := by
      intro he
      exact hx (by rw [← he, timesFive_val]; exact dvd_mul_right _ _)
    exact if_neg hne
  have hm : MeasurableSet {u | proj n u = x} := by
    have hc := proj_measurable n (fun a => a.val)
    have he : {u | proj n u = x} = (fun u => (proj n u).val) ⁻¹' {x.val} := by
      ext u
      exact (ZMod.val_injective _).eq_iff.symm
    rw [he]
    exact hc (measurableSet_singleton _)
  have hi : (∫ u, F (proj n u) ∂omega) = (omega.real {u | proj n u = x} : ℂ) := by
    have he : (fun u => F (proj n u)) =
        Set.indicator {u | proj n u = x} (fun _ => (1:ℂ)) := by
      funext u
      simp [F, Set.indicator]
    rw [he,integral_indicator hm, setIntegral_const]
    exact Complex.real_smul.trans (mul_one _)
  rw [hi,hF,Finset.sum_eq_zero (fun i _ => hz i),sub_zero] at hs
  have hs' : 4*5^n*omega.real {u | proj n u = x} = 1 := by exact_mod_cast hs
  rw [pow_succ]
  field_simp
  linarith

theorem root_of_depth (x : H) (s : ℕ) (hx : depth x ≤ s) :
    ∃ i : Fin (5^s), x = root s i := by
  obtain ⟨k,hk⟩ := (depth_le _ _).mp hx
  have hk' : (0:ℝ) ≤ k := hk ▸ mul_nonneg (by positivity) x.property.2.1
  have hk'' : (k:ℝ) < 5^s := by
    rw [← hk]
    exact mul_lt_of_lt_one_right (by positivity) x.property.2.2
  have hi : 0 ≤ k := by exact_mod_cast hk'
  have hu : k.toNat < (5:ℕ)^s := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg hi]
    exact_mod_cast hk''
  refine ⟨⟨k.toNat,hu⟩,Subtype.ext ?_⟩
  change fiveRep x = (k.toNat:ℝ)/(5:ℝ)^s
  rw [eq_div_iff (by positivity), mul_comm, hk]
  exact_mod_cast (Int.toNat_of_nonneg hi).symm

theorem cylinder (s : ℕ) (x : H) (hx : depth x = s+1) :
    omega.real {u | jump s u = x} = (5/4)/(5:ℝ)^(s+1) := by
  obtain ⟨i,rfl⟩ := root_of_depth x (s+1) hx.le
  have hi : ¬ 5 ∣ i.val := by
    rintro ⟨k,hk⟩
    have hd : depth (root (s+1) i) ≤ s := by
      refine (depth_le _ _).mpr ⟨k,?_⟩
      rw [root_rep, hk]
      push_cast
      rw [pow_succ]
      field_simp
    omega
  have he : {u | jump s u = root (s+1) i} = {u | proj s u = (i.val : Residue s)} := by
    ext u
    have hju : jump s u = root (s+1) ⟨(proj s u).val, ZMod.val_lt _⟩ := by
      apply Subtype.ext
      change fiveRep (jump s u) = _
      rw [jump_rep, representative, Int.cast_natCast]
      rfl
    rw [mem_setOf_eq,mem_setOf_eq,hju,(root_injective _).eq_iff, Fin.ext_iff,
      ← (ZMod.val_injective _).eq_iff, ZMod.val_natCast_of_lt i.isLt]
  rw [he]
  exact proj_mass _ _ (by rw [ZMod.val_natCast_of_lt i.isLt]; exact hi)


/-! ## Character orthogonality restricted to the units -/

def char (n : ℕ) (q : ℤ) (u : Units₅) := character q (jump n u)

def value (n : ℕ) (q : ℤ) (k : Residue n) :=
  character q (root (n+1) ⟨k.val, ZMod.val_lt _⟩)

lemma char_eq_value (n : ℕ) (q : ℤ) (u : Units₅) : char n q u = value n q (proj n u) := by
  rw [char, value, character, character, jump_rep, representative, Int.cast_natCast, root_rep]
  rfl

lemma char_continuous (n : ℕ) (q : ℤ) : Continuous (char n q) := by
  simp_rw [show char n q = fun u => value n q (proj n u) from funext (char_eq_value n q)]
  exact proj_continuous n _

lemma char_norm (n : ℕ) (q : ℤ) (u : Units₅) : ‖char n q u‖ = 1 := character_norm _ _

lemma char_mul (n : ℕ) (q p : ℤ) (u : Units₅) :
    char n q u * char n p u = char n (q+p) u := character_mul _ _ _

lemma char_conj (n : ℕ) (q : ℤ) (u : Units₅) :
    conj (char n q u) = char n (-q) u := character_conj _ _

lemma char_integrable (n : ℕ) (q : ℤ) : Integrable (char n q) omega :=
  Integrable.of_bound (char_continuous _ _).aestronglyMeasurable 1
    (Eventually.of_forall fun u => (char_norm _ _ u).le)

lemma root_sum (n : ℕ) (q : ℤ) :
    ∑ i : Fin (5^n), character q (root n i) =
    if (5:ℤ)^n ∣ q then (5:ℂ)^n else 0 := by
  have he := orthogonality n q
  rw [Complex.ofReal_pow, Complex.ofReal_ofNat] at he
  have hn : (5:ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← mul_inv_cancel_left₀ hn (∑ i : Fin (5^n), character q (root n i)), he]
  split <;> simp

def equivResidue (n : ℕ) : Fin (5^(n+1)) ≃ Residue n where
  toFun i := i.val
  invFun x := ⟨x.val,ZMod.val_lt _⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

lemma value_sum (n : ℕ) (q : ℤ) :
    ∑ x : Residue n, value n q x =
    if (5:ℤ)^(n+1) ∣ q then (5:ℂ)^(n+1) else 0 := by
  rw [← Equiv.sum_comp (equivResidue n) (value n q), ← root_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change character q (root (n+1) ((equivResidue n).symm (equivResidue n i))) = _
    rw [Equiv.symm_apply_apply]

lemma multiple_sum (n : ℕ) (q : ℤ) :
    ∑ i : Fin (5^n), value n q (timesFive n i) =
    if (5:ℤ)^n ∣ q then (5:ℂ)^n else 0 := by
  rw [← root_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [value, character, character, root_rep, root_rep]
  dsimp only
  rw [timesFive_val, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  rw [mul_div_mul_left _ _ (by norm_num : (5:ℝ) ≠ 0)]

def kernel (n : ℕ) (q : ℤ) : ℂ :=
  if (5:ℤ)^(n+1) ∣ q then 1 else if (5:ℤ)^n ∣ q then -(1/4) else 0

theorem char_mean (n : ℕ) (q : ℤ) : (∫ u, char n q u ∂omega) = kernel n q := by
  have hs := unit_integral n (value n q)
  rw [value_sum, multiple_sum] at hs
  simp_rw [← char_eq_value] at hs
  have hn : 4*(5:ℂ)^n ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  refine mul_left_cancel₀ hn ?_
  rw [hs,kernel]
  by_cases hh : (5:ℤ)^(n+1) ∣ q
  · have h := (pow_dvd_pow (5:ℤ) (Nat.le_succ n)).trans hh
    rw [if_pos hh, if_pos h, if_pos hh, pow_succ]
    ring
  rw [if_neg hh, if_neg hh]
  split <;> ring

lemma kernel_trivial {n : ℕ} {q : ℤ} (hq : ¬5 ∣ q) (hn : 0 < n) : kernel n q = 0 := by
  have h : ¬ (5:ℤ)^n ∣ q := fun h => hq ((dvd_pow_self _ hn.ne').trans h)
  rw [kernel, if_neg (fun hh => h ((pow_dvd_pow _ (Nat.le_succ _)).trans hh)), if_neg h]

lemma kernel_first {q : ℤ} (hq : ¬5 ∣ q) : kernel 0 q = -(1/4) := by
  simp [kernel,hq]

lemma char_scale (n k : ℕ) (q : ℤ) (u : Units₅) :
    char (n+k) (5^k*q) u = char n q u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact (character_succ (5^k*q) (n+k) u).trans ih

lemma char_prod_low {m n : ℕ} (hm : m < n) (a b : ℤ) (hb : ¬5 ∣ b) :
    (∫ u, char m a u * char n b u ∂omega) = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm.le
  have hk : k ≠ 0 := by omega
  have he : (fun u => char m a u * char (m+k) b u) =
      char (m+k) (5^k * a + b) := by
    funext u
    rw [← char_scale m k a u, char_mul]
  rw [he, char_mean]
  apply kernel_trivial _ (by omega)
  exact fun h => hb ((dvd_add_right ((dvd_pow_self (5:ℤ) hk).trans
    (dvd_mul_right _ a))).mp h)

theorem char_prod {m n : ℕ} (a b : ℤ) (ha : ¬5 ∣ a) (hb : ¬5 ∣ b) :
    (∫ u, char m a u * char n b u ∂omega) =
      if m = n then kernel n (a+b) else 0 := by
  rcases lt_trichotomy m n with h|h|h
  · rw [if_neg h.ne, char_prod_low h _ _ hb]
  · subst m
    simp_rw [char_mul]
    rw [if_pos trivial, char_mean]
  rw [if_neg h.ne']
  simp_rw [mul_comm (char m a _)]
  exact char_prod_low h _ _ ha

/-- Contribution of a density summand to the rate at one integer unit. -/
def contribution (J : ℝ) (y : Sites 5) (f : Units₅ → ℂ) (n : ℕ) :=
  (↑(rho 5 J ^ n) : ℂ) * ∫ u, (1 - char n y.val u) * f u ∂omega

def increment (J : ℝ) (y : Sites 5) (f : Units₅ → ℂ) :=
  ∑' n, contribution J y f n

lemma char_prod_integrable (n m : ℕ) (q b : ℤ) :
    Integrable (fun u => char n q u * char m b u) omega := by
  refine Integrable.of_bound
    ((char_continuous _ _).mul (char_continuous _ _)).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun u => by rw [norm_mul, char_norm, char_norm, one_mul]

theorem char_contribution (J : ℝ) (y f : Sites 5) (s : ℕ) (hs : 0 < s) (n : ℕ) :
    contribution J y (char s (-f.val)) n =
      if n = s then -(↑(rho 5 J ^ s) : ℂ) * kernel s (y.val-f.val) else 0 := by
  have hf : ¬ 5 ∣ -f.val := by simpa using f.property
  rw [contribution]
  simp_rw [sub_mul, one_mul]
  rw [integral_sub (char_integrable _ _) (char_prod_integrable _ _ _ _), char_mean,
    kernel_trivial hf hs, char_prod _ _ y.property hf]
  split
  next h => subst n; rw [sub_eq_add_neg y.val f.val, zero_sub, mul_neg, neg_mul]
  simp

/-- Character perturbation formula at depth s+1. -/
theorem increment_character (J : ℝ) (y f : Sites 5) (s : ℕ) (hs : 0 < s) :
    increment J y (char s (-f.val)) =
    -(↑(rho 5 J ^ s) : ℂ) * kernel s (y.val-f.val) := by
  unfold increment
  simp_rw [char_contribution J y f s hs]
  exact (hasSum_ite_eq _ _).tsum_eq

lemma base_contribution (J : ℝ) (y : Sites 5) (n : ℕ) :
    contribution J y (fun _ => 1) n =
    (↑(rho 5 J ^ n) : ℂ) + if n = 0 then (1/4 : ℂ) else 0 := by
  rw [contribution]
  simp_rw [mul_one]
  rw [integral_sub (integrable_const _) (char_integrable _ _), char_mean]
  rcases eq_or_ne n 0 with rfl|h
  · rw [kernel_first y.property]
    simp
  rw [kernel_trivial y.property (Nat.pos_of_ne_zero h)]
  simp [h]

theorem base_increment (J : ℝ) (hJ : 0 < J) (y : Sites 5) :
    increment J y (fun _ => 1) = (AtomicMellin.uniformValue 5 J : ℂ) := by
  have hs := Complex.hasSum_ofReal.mpr (hasSum_geometric_of_lt_one
    (ReturnBridge.rho_pos J).le (ReturnBridge.rho_lt hJ))
  unfold increment
  simp_rw [base_contribution]
  rw [(hs.add (hasSum_ite_eq (0:ℕ) (1/4:ℂ))).tsum_eq, AtomicMellin.uniformValue]
  push_cast
  norm_num

#print axioms unit_integral
#print axioms cylinder
#print axioms char_mean
#print axioms increment_character
#print axioms base_increment
end UnitHaar
