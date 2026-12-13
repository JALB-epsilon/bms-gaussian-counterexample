import PoissonLaw
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Holomorphic perturbations of the Poisson law in the conductor weight -/
open Set Real Complex Filter MeasureTheory
open AbsoluteMoment.Atomic FiveConvolution PoissonLaw
open scoped Topology ComplexConjugate
noncomputable section
namespace WeightedPerturbation
local notation "H" => FiveResidue
abbrev Row := FiveResidue → ℂ

def fourier (f : Row) (q : ℤ) : ℂ := ∑' x, character q x * f x

def convolution (f g : Row) (x : H) : ℂ := ∑' y, f y * g (x-y)

def Dominated (J C : ℝ) (f : Row) : Prop := ∀ x, ‖f x‖ ≤ C * P J x

variable {J C D : ℝ} {f g : Row}

lemma Dominated.nonneg (h : Dominated J C f) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (P_pos J _)

lemma Dominated.summable (hp : Summable (P J)) (h : Dominated J C f) :
    Summable f := (hp.mul_left C).of_norm_bounded h

lemma Dominated.fourier_summable (hp : Summable (P J)) (h : Dominated J C f) (q : ℤ) :
    Summable (fun x => character q x * f x) := by
  refine (hp.mul_left C).of_norm_bounded fun x => ?_
  rw [norm_mul, character_norm, one_mul]
  exact h x

lemma product_bound (hf : Dominated J C f) (hg : Dominated J D g) (x y : H) :
    ‖f y * g (x-y)‖ ≤ C * D * (P J y * P J (x-y)) := by
  rw [norm_mul, mul_mul_mul_comm C D]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ((norm_nonneg _).trans (hf _))

lemma convolution_summable (hp : Summable (P J)) (hf : Dominated J C f)
    (hg : Dominated J D g) (x : H) :
    Summable (fun y => f y * g (x-y)) :=
  ((conv_summable (P_mass hp) (P_mass hp) x).mul_left (C*D)).of_norm_bounded
    (product_bound hf hg x)

theorem Dominated.conv (hJ : 0 < J) (hp : Summable (P J)) (hf : Dominated J C f)
    (hg : Dominated J D g) :
    Dominated J (C * D * (2 * size J)) (convolution f g) := by
  intro x
  have hs := (conv_summable (P_mass hp) (P_mass hp) x).mul_left (C*D)
  letI : FiniteDimensional ℝ ℂ := Complex.instFiniteDimensionalReal
  have ht := (convolution_summable hp hf hg x).norm
  refine (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum (product_bound hf hg x) hs).trans ?_)
  rw [tsum_mul_left, mul_assoc (C * D)]
  exact mul_le_mul_of_nonneg_left (conv_P hJ hp x) (mul_nonneg hf.nonneg hg.nonneg)

theorem fourier_convolution (hp : Summable (P J)) (hf : Dominated J C f)
    (hg : Dominated J D g) (q : ℤ) :
    fourier (convolution f g) q = fourier f q * fourier g q := by
  have hm := P_mass hp
  have hs := mix_summable hm.nonneg hm.shift (hm.total.mul_right (size J))
  have ht : Summable (Function.uncurry
      (fun y x => character q x * (f y * g (x-y)))) := by
    refine (hs.mul_left (C*D)).of_norm_bounded ?_
    rintro ⟨y,x⟩
    dsimp only [Function.uncurry]
    rw [norm_mul, character_norm, one_mul]
    exact product_bound hf hg _ _
  unfold fourier convolution
  rw [← tsum_mul_right]
  simp_rw [← tsum_mul_left]
  rw [ht.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← (Equiv.addLeft y).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [show (Equiv.addLeft y) x = y+x from rfl, character_add, add_sub_cancel_left]
  ring

lemma fourier_real (f : H → ℝ) (q : ℤ) :
    fourier (fun x => (f x : ℂ)) q = transform f q := rfl

lemma fourier_zero (f : Row) : fourier f 0 = ∑' x, f x := by
  simp [fourier, character, phase]

def RealRow (f : Row) := ∀ x, conj (f x) = f x

theorem RealRow.conv (hf : RealRow f) (hg : RealRow g) :
    RealRow (convolution f g) := by
  intro x
  rw [convolution, Complex.conj_tsum]
  exact tsum_congr fun y => by rw [map_mul, hf y, hg (x-y)]

/-! ## Repeated convolution with the normalized correction -/

def iter (b f : Row) : ℕ → Row
  | 0 => f
  | n+1 => convolution b (iter b f n)

def growth (J C : ℝ) := C * (2 * size J)

lemma growth_pos (hp : Summable (P J)) (hC : 0 < C) : 0 < growth J C :=
  mul_pos hC (mul_pos (by norm_num) (size_pos hp))

variable {b : Row} {U : ℝ}

lemma iter_bound (hJ : 0 < J) (hp : Summable (P J)) (hb : Dominated J C b)
    (hf : Dominated J U f) (n : ℕ) :
    Dominated J (growth J C ^ n * U) (iter b f n) := by
  induction n with
  | zero => simpa [iter] using hf
  | succ n ih =>
    rw [iter, show growth J C ^ (n+1)*U = C*(growth J C^n * U)*(2*size J) by
      rw [pow_succ, growth]; ring]
    exact Dominated.conv hJ hp hb ih

theorem fourier_iter (hJ : 0 < J) (hp : Summable (P J)) (hb : Dominated J C b)
    (hf : Dominated J U f) (q : ℤ) (n : ℕ) :
    fourier (iter b f n) q = fourier b q ^ n * fourier f q := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter, fourier_convolution hp hb (iter_bound hJ hp hb hf n), ih, pow_succ']
    ring

theorem iter_real (hb : RealRow b) (hf : RealRow f) (n : ℕ) : RealRow (iter b f n) := by
  induction n with
  | zero => exact hf
  | succ _ ih => exact hb.conv ih

variable {S : Set ℂ} {β : ℂ → Row} {a : ℂ → ℂ}

theorem iter_diff (hJ : 0 < J) (hp : Summable (P J)) (hS : IsOpen S)
    (hb : ∀ z ∈ S, Dominated J C (β z)) (hf : Dominated J U f)
    (hd : ∀ x, DifferentiableOn ℂ (fun z => β z x) S) (n : ℕ) (x : H) :
    DifferentiableOn ℂ (fun z => iter (β z) f n x) S := by
  induction n generalizing x with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    have hs := (conv_summable (P_mass hp) (P_mass hp) x).mul_left (C*(growth J C^n*U))
    exact Complex.differentiableOn_tsum_of_summable_norm hs
      (fun y => (hd y).mul (ih (x-y))) hS
      (fun y z hz => product_bound (hb z hz) (iter_bound hJ hp (hb z hz) hf n) x y)

/-! ## The analytic quotient after removing the zeroth term -/

def piece (b f : Row) (a : ℂ) (n : ℕ) (x : H) : ℂ :=
  (invFact (n+1) : ℂ) * a^n * iter b f (n+1) x

def quotient (b f : Row) (a : ℂ) (x : H) : ℂ := ∑' n, piece b f a n x

def corrected (b f : Row) (a : ℂ) (x : H) := f x + a * quotient b f a x

lemma invFact_le_one (n : ℕ) : invFact n ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)

variable {t : ℂ}

theorem piece_bound (hJ : 0 < J) (hp : Summable (P J)) (hb : Dominated J C b)
    (hf : Dominated J U f) (ht : ‖t‖ * growth J C ≤ 1/2) (n : ℕ) (x : H) :
    ‖piece b f t n x‖ ≤ (1/2:ℝ)^n * (growth J C * U * P J x) := by
  have hg : 0 ≤ growth J C := mul_nonneg hb.nonneg
    (mul_nonneg (by norm_num) (size_pos hp).le)
  have hu := hf.nonneg
  have hx := P_pos J x
  rw [piece, norm_mul, norm_mul, Complex.norm_of_nonneg (invFact_nonneg _), norm_pow]
  calc
    _ ≤ (1 * ‖t‖^n) * (growth J C ^ (n+1) * U * P J x) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (invFact_le_one _) (by positivity))
        (iter_bound hJ hp hb hf _ x) (norm_nonneg _) (by positivity)
    _ = (‖t‖ * growth J C)^n * (growth J C * U * P J x) := by rw [pow_succ, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hg) ht _) (by positivity)

lemma half_sum : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1) using 1
  norm_num

theorem quotient_bound (hJ : 0 < J) (hp : Summable (P J)) (hb : Dominated J C b)
    (hf : Dominated J U f) (ht : ‖t‖ * growth J C ≤ 1/2) :
    Dominated J (2 * growth J C * U) (quotient b f t) := by
  intro x
  have hu := half_sum.mul_right (growth J C * U * P J x)
  have hs := hu.summable.of_norm_bounded (piece_bound hJ hp hb hf ht · x)
  rw [mul_assoc 2 (growth J C) U, mul_assoc 2 (growth J C*U)]
  exact hs.hasSum.norm_le_of_bounded hu (piece_bound hJ hp hb hf ht · x)

theorem quotient_diff (hJ : 0 < J) (hp : Summable (P J)) (hS : IsOpen S)
    (hb : ∀ z ∈ S, Dominated J C (β z)) (hf : Dominated J U f)
    (hd : ∀ x, DifferentiableOn ℂ (fun z => β z x) S)
    (ha : DifferentiableOn ℂ a S) (ht : ∀ z ∈ S, ‖a z‖ * growth J C ≤ 1/2)
    (x : H) : DifferentiableOn ℂ (fun z => quotient (β z) f (a z) x) S := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n z => piece (β z) f (a z) n x)
    (half_sum.summable.mul_right (growth J C * U * P J x)) ?_ hS ?_
  · intro n
    exact ((differentiableOn_const _).mul (ha.pow n)).mul (iter_diff hJ hp hS hb hf hd (n+1) x)
  exact fun n z hz => piece_bound hJ hp (hb z hz) hf (ht z hz) n x

theorem quotient_real (hb : RealRow b) (hf : RealRow f) (ht : conj t = t) :
    RealRow (quotient b f t) := by
  intro x
  rw [quotient, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [piece, map_mul, map_mul, map_pow, Complex.conj_ofReal, ht, iter_real hb hf _ x]

theorem corrected_real (hb : RealRow b) (hf : RealRow f) (ht : conj t = t) :
    RealRow (corrected b f t) := by
  intro x
  rw [corrected, map_add, map_mul, ht, hf x, quotient_real hb hf ht x]

/-! ## Transform and total mass of the perturbed law -/

theorem fourier_quotient (hJ : 0 < J) (hp : Summable (P J)) (hb : Dominated J C b)
    (hf : Dominated J U f) (ht : ‖t‖ * growth J C ≤ 1/2) (q : ℤ) :
    fourier (quotient b f t) q =
    ∑' n, (invFact (n+1) : ℂ) * t^n * (fourier b q ^ (n+1) * fourier f q) := by
  have hg : 0 ≤ growth J C := mul_nonneg hb.nonneg
    (mul_nonneg (by norm_num) (size_pos hp).le)
  have hu := hf.nonneg
  have hs := half_sum.summable.mul_of_nonneg (hp.mul_left (growth J C * U))
    (fun _ => by positivity) (fun x => mul_nonneg (mul_nonneg hg hu) (P_pos J x).le)
  have hs' : Summable (Function.uncurry (fun n x => character q x * piece b f t n x)) := by
    refine hs.of_norm_bounded ?_
    rintro ⟨n,x⟩
    dsimp only [Function.uncurry]
    rw [norm_mul, character_norm, one_mul]
    exact piece_bound hJ hp hb hf ht n x
  rw [fourier]
  unfold quotient
  have he (x : H) : character q x * (∑' n, piece b f t n x) =
      ∑' n, character q x * piece b f t n x := (tsum_mul_left).symm
  simp_rw [he]
  rw [hs'.tsum_comm]
  refine tsum_congr fun n => ?_
  rw [← fourier_iter hJ hp hb hf q (n+1), fourier, ← tsum_mul_left]
  exact tsum_congr fun x => by rw [piece]; ring

theorem fourier_corrected (hJ : 0 < J) (hp : Summable (P J)) (hb : Dominated J C b)
    (hf : Dominated J U f) (ht : ‖t‖ * growth J C ≤ 1/2) (q : ℤ) :
    fourier (corrected b f t) q = cexp (t * fourier b q) * fourier f q := by
  have hh := quotient_bound hJ hp hb hf ht
  have he : fourier (corrected b f t) q =
      fourier f q + t * fourier (quotient b f t) q := by
    unfold fourier
    rw [← tsum_mul_left, ← (hf.fourier_summable hp q).tsum_add ((hh.fourier_summable hp q).mul_left t)]
    exact tsum_congr fun x => by rw [corrected]; ring
  have hx : HasSum (fun n => (invFact n : ℂ) * (t * fourier b q)^n)
      (cexp (t * fourier b q)) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa only [invFact, Complex.ofReal_inv, Complex.ofReal_natCast,
      NormedSpace.expSeries_apply_eq, smul_eq_mul] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (t * fourier b q)
  rw [he, fourier_quotient hJ hp hb hf ht, ← hx.tsum_eq, hx.summable.tsum_eq_zero_add]
  rw [show (invFact 0 : ℂ) = 1 by simp [invFact], pow_zero, one_mul, add_mul, one_mul,
    ← tsum_mul_left, ← tsum_mul_right]
  congr 1
  refine tsum_congr fun n => ?_
  rw [mul_pow, pow_succ t]
  ring

theorem corrected_hasSum (hJ : 0 < J) (hp : Summable (P J)) (hb : Dominated J C b)
    (hf : Dominated J U f) (ht : ‖t‖ * growth J C ≤ 1/2)
    (hf' : HasSum f 1) (hb' : t * fourier b 0 = 0) :
    HasSum (corrected b f t) 1 := by
  have hu := quotient_bound hJ hp hb hf ht
  have hs : Summable (corrected b f t) := hf'.summable.add ((hu.summable hp).mul_left t)
  have he : (∑' x, corrected b f t x) = 1 := by
    rw [← fourier_zero, fourier_corrected hJ hp hb hf ht, hb', Complex.exp_zero,
      one_mul, fourier_zero, hf'.tsum_eq]
  exact he ▸ hs.hasSum

#print axioms fourier_convolution
#print axioms iter_diff
#print axioms quotient_bound
#print axioms quotient_diff
#print axioms fourier_corrected
#print axioms corrected_hasSum
end WeightedPerturbation
