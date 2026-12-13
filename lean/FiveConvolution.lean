import ExplicitRows

/-! # Discrete convolution on the canonical residues of ℤ[1/5] -/
open Set Real Complex Filter MeasureTheory
open AbsoluteMoment.Atomic
noncomputable section
namespace FiveConvolution
local notation "H" => FiveResidue

private def rep (x : ℝ) (hx : x ∈ baseFive) : H :=
  ⟨Int.fract x, baseFive.sub_mem hx (int_mem_baseFive ⌊x⌋),
    Int.fract_nonneg x, Int.fract_lt_one x⟩

private def addRep (x y : H) : H := rep (x.val + y.val) (baseFive.add_mem x.property.1 y.property.1)

private def subRep (x y : H) : H := rep (x.val - y.val) (baseFive.sub_mem x.property.1 y.property.1)

private def negRep (x : H) : H := rep (-x.val) (baseFive.neg_mem x.property.1)

private def zeroRep : H := ⟨0, baseFive.zero_mem, le_rfl, zero_lt_one⟩

scoped instance : Zero H := ⟨zeroRep⟩
scoped instance : Add H := ⟨addRep⟩
scoped instance : Neg H := ⟨negRep⟩
scoped instance : Sub H := ⟨subRep⟩

scoped instance : AddCommGroup H where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    apply Subtype.ext
    change Int.fract (Int.fract (x.val + y.val) + z.val) =
      Int.fract (x.val + Int.fract (y.val + z.val))
    apply Int.fract_eq_fract.mpr
    refine ⟨⌊y.val + z.val⌋ - ⌊x.val + y.val⌋, ?_⟩
    rw [Int.cast_sub, Int.fract, Int.fract]
    ring
  zero_add x := by
    apply Subtype.ext
    change Int.fract (0 + x.val) = x.val
    rw [zero_add, Int.fract_eq_self.mpr x.property.2]
  add_zero x := by
    apply Subtype.ext
    change Int.fract (x.val + 0) = x.val
    rw [add_zero, Int.fract_eq_self.mpr x.property.2]
  add_comm x y := by
    apply Subtype.ext
    change Int.fract (x.val+y.val) = Int.fract (y.val+x.val)
    rw [add_comm]
  neg_add_cancel x := by
    apply Subtype.ext
    change Int.fract (Int.fract (-x.val) + x.val) = 0
    exact Int.fract_eq_iff.mpr ⟨le_rfl, zero_lt_one, -⌊-x.val⌋, by rw [Int.fract, Int.cast_neg]; ring⟩
  sub_eq_add_neg x y := by
    apply Subtype.ext
    change Int.fract (x.val-y.val) = Int.fract (x.val+Int.fract (-y.val))
    exact Int.fract_eq_fract.mpr ⟨⌊-y.val⌋, by rw [Int.fract]; ring⟩

lemma sub_rep (x y : H) : fiveRep (x - y) = Int.fract (fiveRep x - fiveRep y) := rfl

lemma add_rep (x y : H) : fiveRep (x + y) = Int.fract (fiveRep x + fiveRep y) := rfl

lemma zero_rep : fiveRep 0 = 0 := rfl

open scoped Classical

def dividesAt (x : H) (n : ℕ) : Prop := ∃ k : ℤ, (5:ℝ)^n * fiveRep x = k

lemma dividesAt_some (x : H) : ∃ n, dividesAt x n := x.property.1

def depth (x : H) : ℕ := Nat.find (dividesAt_some x)

theorem depth_le (x : H) (n : ℕ) : depth x ≤ n ↔ dividesAt x n := by
  refine ⟨?_, Nat.find_min' (dividesAt_some x)⟩
  intro h
  obtain ⟨k,hk⟩ : dividesAt x (depth x) := Nat.find_spec (dividesAt_some x)
  refine ⟨5^(n - depth x) * k, ?_⟩
  push_cast
  rw [← hk, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

@[simp] theorem depth_zero : depth 0 = 0 := Nat.eq_zero_of_le_zero
  ((depth_le 0 0).mpr ⟨0, by simp [zero_rep]⟩)

theorem depth_sub_le (x y : H) : depth (x-y) ≤ max (depth x) (depth y) := by
  let n := max (depth x) (depth y)
  obtain ⟨k,hk⟩ := (depth_le x n).mp (le_max_left ..)
  obtain ⟨l,hl⟩ := (depth_le y n).mp (le_max_right ..)
  refine (depth_le (x-y) n).mpr ⟨k - l - 5^n * ⌊fiveRep x - fiveRep y⌋, ?_⟩
  rw [sub_rep, Int.fract, mul_sub, mul_sub, hk, hl]
  push_cast
  rfl

theorem depth_sub_of_lt {x y : H} (h : depth y < depth x) : depth (x-y) = depth x := by
  have ht := depth_sub_le x (x-y)
  rw [sub_sub_cancel] at ht
  have hu := depth_sub_le x y
  rw [max_eq_left h.le] at hu
  have hz := depth_sub_le (x-y) (-y)
  have hn := depth_sub_le 0 y
  rw [zero_sub, depth_zero, max_eq_right (Nat.zero_le _)] at hn
  rw [sub_neg_eq_add, sub_add_cancel] at hz
  omega

theorem depth_sub_of_gt {x y : H} (h : depth x < depth y) : depth (x-y) = depth y := by
  have ht := depth_sub_le x (x-y)
  rw [sub_sub_cancel] at ht
  have hu := depth_sub_le x y
  omega

def character (q : ℤ) (u : H) : ℂ := phase (2*π*q) (fiveRep u)

lemma character_add (q : ℤ) (x y : H) : character q (x+y) = character q x * character q y := by
  simp only [character, phase, add_rep, Int.fract, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← Complex.exp_add]
  have h : 2 * (π:ℂ) * q * (↑(fiveRep x) + ↑(fiveRep y) - ↑⌊fiveRep x + fiveRep y⌋) * I =
      2 * (π:ℂ) * q * ↑(fiveRep x) * I + 2 * (π:ℂ) * q * ↑(fiveRep y) * I +
      (↑(-q*⌊fiveRep x+fiveRep y⌋ : ℤ) : ℂ) * (2 * ↑π * I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma character_norm (q : ℤ) (x : H) : ‖character q x‖ = 1 := by
  simpa [character, phase] using Complex.norm_exp_ofReal_mul_I (2*π*q * fiveRep x)

@[simp] lemma character_zero (q : ℤ) : character q 0 = 1 := by simp [character, phase, zero_rep]

/-! ## Convolution and its transform -/

structure Mass (f : H → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ f u
  total : HasSum f a

def transform (f : H → ℝ) (q : ℤ) : ℂ := ∑' x, character q x * (f x : ℂ)

def mix {ι : Type*} (w : ι → ℝ) (f : ι → H → ℝ) (x : H) : ℝ := ∑' i, w i * f i x

def conv (f g : H → ℝ) : H → ℝ := mix f (fun y x => g (x-y))

variable {ι : Type*} {w : ι → ℝ} {F : ι → H → ℝ} {a : ι → ℝ} {A : ℝ}

lemma mix_summable (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, Mass (F i) (a i))
    (hs : HasSum (fun i => w i * a i) A) :
    Summable (Function.uncurry (fun i x => w i * F i x)) := by
  refine (summable_prod_of_nonneg (fun i => mul_nonneg (hw i.1) ((hf i.1).nonneg i.2))).mpr ?_
  exact ⟨fun i => ((hf i).total.mul_left (w i)).summable,
    hs.summable.congr (fun i => ((hf i).total.mul_left (w i)).tsum_eq.symm)⟩

theorem mix_mass (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, Mass (F i) (a i))
    (hs : HasSum (fun i => w i * a i) A) : Mass (mix w F) A := by
  have h := mix_summable hw hf hs
  have h' := ((Equiv.prodComm H ι).summable_iff.mpr h).prod
  refine ⟨fun x => tsum_nonneg fun i => mul_nonneg (hw i) ((hf i).nonneg x), ?_⟩
  have hm : (∑' x, mix w F x) = A := by
    unfold mix
    rw [h.tsum_comm]
    exact (hs.congr_fun (fun i => ((hf i).total.mul_left (w i)).tsum_eq)).tsum_eq
  exact hm ▸ (show HasSum (mix w F) (∑' x, mix w F x) from h'.hasSum)

lemma mix_fiber (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, Mass (F i) (a i))
    (hs : HasSum (fun i => w i * a i) A) (x : H) :
    Summable (fun i => w i * F i x) :=
  ((Equiv.prodComm H ι).summable_iff.mpr (mix_summable hw hf hs)).prod_factor x

theorem transform_mix (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, Mass (F i) (a i))
    (hs : HasSum (fun i => w i * a i) A) (q : ℤ) :
    transform (mix w F) q = ∑' i, (w i : ℂ) * transform (F i) q := by
  have hc : Summable (Function.uncurry (fun i x => character q x * (↑(w i * F i x) : ℂ))) := by
    refine (mix_summable hw hf hs).of_norm_bounded ?_
    rintro ⟨i,x⟩
    dsimp only [Function.uncurry]
    rw [norm_mul, character_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hw i) ((hf i).nonneg x))]
  unfold transform mix
  simp_rw [Complex.ofReal_tsum, ← tsum_mul_left]
  rw [hc.tsum_comm]
  refine tsum_congr (fun i => tsum_congr (fun x => ?_))
  rw [Complex.ofReal_mul]
  ring

variable {f g : H → ℝ} {b c : ℝ}

lemma Mass.shift (hg : Mass g c) (y : H) : Mass (fun x => g (x-y)) c :=
  ⟨fun _ => hg.nonneg _, (Equiv.subRight y).hasSum_iff.mpr hg.total⟩

lemma Mass.reverse (hg : Mass g c) (y : H) : Mass (fun x => g (y-x)) c :=
  ⟨fun _ => hg.nonneg _, (Equiv.subLeft y).hasSum_iff.mpr hg.total⟩

theorem Mass.conv (hf : Mass f b) (hg : Mass g c) : Mass (conv f g) (b*c) :=
  mix_mass hf.nonneg hg.shift (hf.total.mul_right _)

lemma conv_summable (hf : Mass f b) (hg : Mass g c) (x : H) :
    Summable (fun y => f y * g (x-y)) :=
  mix_fiber hf.nonneg hg.shift (hf.total.mul_right _) x

lemma transform_shift (g : H → ℝ) (q : ℤ) (y : H) :
    transform (fun x => g (x-y)) q = character q y * transform g q := by
  unfold transform
  rw [← (Equiv.addLeft y).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp [character_add, mul_assoc]

theorem transform_conv (hf : Mass f b) (hg : Mass g c) (q : ℤ) :
    transform (conv f g) q = transform f q * transform g q := by
  rw [conv, transform_mix hf.nonneg hg.shift (hf.total.mul_right _), show transform f q = ∑' x, character q x * (f x : ℂ) from rfl,
    ← tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [transform_shift]
  ring

/-! ## Convolution powers and the compound Poisson law -/

def delta (x : H) : ℝ := if x = 0 then 1 else 0

theorem delta_mass : Mass delta 1 :=
  ⟨fun _ => by unfold delta; split <;> norm_num, hasSum_ite_eq 0 1⟩

@[simp] theorem transform_delta (q : ℤ) : transform delta q = 1 := by
  simp [transform, delta, apply_ite]

def iterate (f : H → ℝ) : ℕ → H → ℝ
  | 0 => delta
  | n+1 => conv f (iterate f n)

theorem iterate_mass (hf : Mass f b) (n : ℕ) : Mass (iterate f n) (b^n) := by
  induction n with
  | zero => simpa [iterate] using delta_mass
  | succ n ih => rw [iterate, pow_succ']; exact hf.conv ih

theorem transform_iterate (hf : Mass f b) (q : ℤ) (n : ℕ) :
    transform (iterate f n) q = transform f q ^ n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [iterate, transform_conv hf (iterate_mass hf n), ih, pow_succ']

def invFact (n : ℕ) : ℝ := (n.factorial : ℝ)⁻¹

lemma invFact_nonneg (n : ℕ) : 0 ≤ invFact n := by unfold invFact; positivity

lemma fact_hasSum (b : ℝ) : HasSum (fun n => invFact n * b^n) (rexp b) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [invFact, NormedSpace.expSeries_apply_eq, smul_eq_mul] using
    NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) b

def convExp (f : H → ℝ) : H → ℝ := mix invFact (iterate f)

def compound (f : H → ℝ) (b : ℝ) (x : H) : ℝ := rexp (-b) * convExp f x

theorem convExp_mass (hf : Mass f b) : Mass (convExp f) (rexp b) :=
  mix_mass invFact_nonneg (iterate_mass hf) (fact_hasSum b)

lemma convExp_summable (hf : Mass f b) (x : H) :
    Summable (fun n => invFact n * iterate f n x) :=
  mix_fiber invFact_nonneg (iterate_mass hf) (fact_hasSum b) x

theorem compound_mass (hf : Mass f b) : Mass (compound f b) 1 := by
  have h := convExp_mass hf
  refine ⟨fun x => mul_nonneg (Real.exp_pos _).le (h.nonneg x), ?_⟩
  simpa only [compound, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using
    h.total.mul_left (rexp (-b))

theorem transform_convExp (hf : Mass f b) (q : ℤ) :
    transform (convExp f) q = cexp (transform f q) := by
  rw [convExp, transform_mix invFact_nonneg (iterate_mass hf) (fact_hasSum b),
    Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (transform f q)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [transform_iterate hf, invFact, Complex.ofReal_inv, Complex.ofReal_natCast,
    NormedSpace.expSeries_apply_eq, smul_eq_mul]

theorem transform_compound (hf : Mass f b) (q : ℤ) :
    transform (compound f b) q = cexp (transform f q - b) := by
  rw [sub_eq_add_neg, Complex.exp_add, ← transform_convExp hf, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp]
  unfold transform compound
  rw [← tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [Complex.ofReal_mul]
  ring

theorem Mass.nonnegative (hf : Mass f b) : 0 ≤ b :=
  hf.total.tsum_eq ▸ tsum_nonneg hf.nonneg

lemma conv_delta (f : H → ℝ) (x : H) : conv f delta x = f x := by
  unfold conv mix
  rw [tsum_eq_single x]
  · simp [delta]
  intro y hy
  simp [delta, sub_ne_zero.mpr (Ne.symm hy)]

/-! ## Upper bound by the largest occupied depth -/

/-- Pair the two possibilities for reaching depth at least r. The new jump or
the earlier sum already has that depth or deeper. -/
theorem iterate_upper (hf : Mass f b) {r : ℕ} {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ y, r ≤ depth y → f y ≤ R) (n : ℕ) (x : H) (hx : r ≤ depth x) :
    iterate f (n+1) x ≤ ((n:ℝ)+1) * b^n * R := by
  induction n generalizing x with
  | zero => simpa [iterate, conv_delta] using h x hx
  | succ n ih =>
    let N := ((n:ℝ)+1) * b^n * R
    have hb := hf.nonnegative
    have hN : 0 ≤ N := by unfold N; positivity
    have hm := iterate_mass hf (n+1)
    have hu := ((hm.reverse x).total.mul_left R).add (hf.total.mul_right N)
    have hc : conv f (iterate f (n+1)) x ≤ R * b^(n+1) + b * N := by
      refine hasSum_le ?_ (conv_summable hf hm x).hasSum hu
      intro y
      by_cases hy : r ≤ depth y
      · exact (mul_le_mul_of_nonneg_right (h y hy) (hm.nonneg _)).trans
          (le_add_of_nonneg_right (mul_nonneg (hf.nonneg _) hN))
      · have hxy : r ≤ depth (x-y) := by rw [depth_sub_of_lt (by omega : depth y < depth x)]; exact hx
        exact (mul_le_mul_of_nonneg_left (ih _ hxy) (hf.nonneg _)).trans
          (le_add_of_nonneg_left (mul_nonneg hr (hm.nonneg _)))
    rw [iterate]
    refine hc.trans_eq ?_
    unfold N
    rw [Nat.cast_succ, pow_succ]
    ring

lemma invFact_succ (n : ℕ) : invFact (n+1) * ((n:ℝ)+1) = invFact n := by
  rw [invFact, invFact, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  rw [mul_right_comm, inv_mul_cancel₀ hn, one_mul]

theorem compound_upper (hf : Mass f b) {R : ℝ} (hr : 0 ≤ R)
    (x : H) (hx : 0 < depth x) (h : ∀ y, depth x ≤ depth y → f y ≤ R) :
    compound f b x ≤ R := by
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  have hm : convExp f x ≤ rexp b * R := by
    have hs := convExp_summable hf x
    unfold convExp mix
    rw [hs.tsum_eq_zero_add, iterate, delta, if_neg hx', mul_zero, zero_add]
    refine hasSum_le ?_ ((summable_nat_add_iff 1).mpr hs).hasSum ((fact_hasSum b).mul_right R)
    intro n
    refine (mul_le_mul_of_nonneg_left (iterate_upper hf hr h n x le_rfl)
      (invFact_nonneg (n+1))).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, invFact_succ]
  rw [compound, Real.exp_neg]
  exact (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq
    (inv_mul_cancel_left₀ (Real.exp_pos _).ne' _)

/-! ## Lower bounds by one or two jumps above a cutoff -/

def low (s : ℕ) (f : H → ℝ) (x : H) := if depth x ≤ s then f x else 0

def shell (s : ℕ) (f : H → ℝ) (x : H) := if depth x = s+1 then f x else 0

structure Slice (f : H → ℝ) (s : ℕ) (L M a : ℝ) : Prop where
  small : Mass (low s f) L
  level : Mass (shell s f) M
  nonneg : 0 ≤ a
  lower : ∀ x, depth x = s+1 → a ≤ f x

variable {s : ℕ} {L M d : ℝ}

theorem iterate_low_le (hf : Mass f b) (h : Slice f s L M d) (n : ℕ) (x : H) :
    iterate (low s f) n x ≤ iterate f n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    refine hasSum_le ?_ (conv_summable h.small (iterate_mass h.small n) x).hasSum
      (conv_summable hf (iterate_mass hf n) x).hasSum
    intro y
    refine mul_le_mul ?_ (ih (x-y)) ((iterate_mass h.small n).nonneg _) (hf.nonneg _)
    unfold low
    split
    · exact le_rfl
    exact hf.nonneg _

lemma iterate_low_zero (f : H → ℝ) (n : ℕ) (x : H) (hx : s < depth x) :
    iterate (low s f) n x = 0 := by
  induction n generalizing x with
  | zero =>
    have hx' : x ≠ 0 := by rintro rfl; simp at hx
    simp [iterate, delta, hx']
  | succ n ih =>
    rw [iterate, conv, mix]
    suffices hh : ∀ y, low s f y * iterate (low s f) n (x-y) = 0 by simp [hh]
    intro y
    by_cases hy : depth y ≤ s
    · rw [ih (x-y) (by rw [depth_sub_of_lt (hy.trans_lt hx)]; exact hx), mul_zero]
    rw [low, if_neg hy, zero_mul]

theorem iterate_lower_one (hf : Mass f b) (h : Slice f s L M d) (n : ℕ)
    (x : H) (hx : depth x = s+1) :
    ((n:ℝ)+1) * L^n * d ≤ iterate f (n+1) x := by
  induction n generalizing x with
  | zero => simpa [iterate, conv_delta] using h.lower x hx
  | succ n ih =>
    let N := ((n:ℝ)+1) * L^n * d
    have hu := (h.small.total.mul_right N).add
      (((iterate_mass h.small (n+1)).reverse x).total.mul_left d)
    have hl : L * N + d * L^(n+1) ≤ iterate f (n+2) x := by
      refine hasSum_le ?_ hu (conv_summable hf (iterate_mass hf (n+1)) x).hasSum
      intro y
      dsimp only [low]
      by_cases hy : depth y ≤ s
      · have hy' : depth (x-y) = s+1 := by
          rw [depth_sub_of_lt (by omega : depth y < depth x), hx]
        rw [if_pos hy, iterate_low_zero f _ _ (by omega : s < depth (x-y)), mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (ih _ hy') (hf.nonneg _)
      rw [if_neg hy, zero_mul, zero_add]
      by_cases hw : s < depth (x-y)
      · rw [iterate_low_zero _ _ _ hw, mul_zero]
        exact mul_nonneg (hf.nonneg _) ((iterate_mass hf (n+1)).nonneg _)
      have he := depth_sub_le x (x-y)
      rw [sub_sub_cancel, hx] at he
      exact mul_le_mul (h.lower y (by omega)) (iterate_low_le hf h _ _)
        ((iterate_mass h.small _).nonneg _) (hf.nonneg _)
    refine le_trans ?_ hl
    unfold N
    rw [Nat.cast_succ, pow_succ]
    exact le_of_eq (by ring)

lemma iterate_two_step (hf : Mass f b) (h : Slice f s L M d) (n : ℕ) (N : ℝ)
    (hN : ∀ x, depth x ≤ s → N ≤ iterate f (n+1) x)
    (x : H) (hx : depth x ≤ s) :
    L*N + M*(((n:ℝ)+1) * L^n * d) ≤ iterate f (n+2) x := by
  have hu := (h.small.total.mul_right N).add (h.level.total.mul_right (((n:ℝ)+1) * L^n * d))
  refine hasSum_le ?_ hu (conv_summable hf (iterate_mass hf (n+1)) x).hasSum
  intro y
  dsimp only [low, shell]
  by_cases hy : depth y ≤ s
  · rw [if_pos hy, if_neg (by omega : depth y ≠ s+1), zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (hN _ ((depth_sub_le x y).trans (max_le hx hy))) (hf.nonneg _)
  rw [if_neg hy, zero_mul, zero_add]
  by_cases hy' : depth y = s+1
  · rw [if_pos hy']
    have hw : depth (x-y) = s+1 := by rw [depth_sub_of_gt (by omega : depth x < depth y), hy']
    exact mul_le_mul_of_nonneg_left (iterate_lower_one hf h _ _ hw) (hf.nonneg _)
  rw [if_neg hy', zero_mul]
  exact mul_nonneg (hf.nonneg _) ((iterate_mass hf _).nonneg _)

theorem iterate_lower_two (hf : Mass f b) (h : Slice f s L M d) (n : ℕ)
    (x : H) (hx : depth x ≤ s) :
    ((n:ℝ)+2)*((n:ℝ)+1)/2 * L^n * M * d ≤ iterate f (n+2) x := by
  induction n generalizing x with
  | zero =>
    refine le_trans ?_ (iterate_two_step hf h 0 0 (fun y _ => (iterate_mass hf _).nonneg y) x hx)
    norm_num
    change 1 * M * d ≤ M * d
    rw [one_mul]
  | succ n ih =>
    refine le_trans ?_ (iterate_two_step hf h (n+1) _ ih x hx)
    rw [Nat.cast_succ, pow_succ]
    exact le_of_eq (by ring)

lemma compound_lower (hf : Mass f b) (x : H) (k : ℕ) (L R : ℝ)
    (h : ∀ n : ℕ, invFact n * L^n * R ≤ invFact (n+k) * iterate f (n+k) x) :
    rexp (L-b) * R ≤ compound f b x := by
  have hs := convExp_summable hf x
  have hu := hasSum_le h ((fact_hasSum L).mul_right R) ((summable_nat_add_iff k).mpr hs).hasSum
  rw [compound, convExp, mix, ← hs.sum_add_tsum_nat_add k, sub_eq_neg_add, Real.exp_add,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.trans (le_add_of_nonneg_left
    (Finset.sum_nonneg (fun n _ => mul_nonneg (invFact_nonneg n) ((iterate_mass hf n).nonneg x)))))
    (Real.exp_pos _).le

theorem compound_lower_one (hf : Mass f b) (h : Slice f s L M d) (x : H)
    (hx : depth x = s+1) : rexp (L-b) * d ≤ compound f b x := by
  refine compound_lower hf x 1 L d ?_
  intro n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (iterate_lower_one hf h n x hx)
    (invFact_nonneg _))
  rw [← mul_assoc, ← mul_assoc, invFact_succ]

theorem compound_lower_two (hf : Mass f b) (h : Slice f s L M d) (x : H)
    (hx : depth x ≤ s) : rexp (L-b) * (M*d/2) ≤ compound f b x := by
  refine compound_lower hf x 2 L (M*d/2) ?_
  intro n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (iterate_lower_two hf h n x hx)
    (invFact_nonneg _))
  have h' : invFact (n+2) * ((n:ℝ)+2) * ((n:ℝ)+1) = invFact n := by
    have hh := invFact_succ (n+1)
    rw [Nat.cast_succ, add_assoc (n:ℝ), one_add_one_eq_two] at hh
    rw [hh, invFact_succ]
  exact le_of_eq (by rw [← h']; ring)

#print axioms depth_sub_le
#print axioms transform_conv
#print axioms compound_mass
#print axioms transform_compound
#print axioms compound_upper
#print axioms compound_lower_one
#print axioms compound_lower_two
end FiveConvolution
