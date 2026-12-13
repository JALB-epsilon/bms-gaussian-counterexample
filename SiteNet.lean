import SiteSigns

/-!
# A three-dimensional finite net for the early sine sums

The three phases are θ, 5^D₀ θ and 5^D₁ θ. The coefficients of those
phases are small digits, regardless of how large D₀ and D₁ become.
Rounding each fractional coordinate down to a grid of mesh N^(-2004)
therefore gives a uniform error at most one after summation.
-/

open Filter Real
open AtomicMellin (Sites rho step)
open SectionSix (Node Tree agree signed)
open scoped Topology BigOperators
noncomputable section
namespace SectionFive.Scale

open Finset


variable (S : Scale)

def Q := S.N^2004
lemma Q_pos : 0 < S.Q := pow_pos S.Npos _

abbrev Point := ℝ × ℝ × ℝ
abbrev Coeff := ℤ × ℤ × ℤ
abbrev Mesh := Fin S.Q × Fin S.Q × Fin S.Q
abbrev Test := Fin 3 × S.Mesh

lemma card_test : Fintype.card S.Test ≤ S.N^6013 := by
  unfold Test Mesh
  erw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Q]
  refine (Nat.mul_le_mul_right _ (by have := S.large; omega : 3 ≤ S.N)).trans_eq ?_
  ring

def snap (x : ℝ) : Fin S.Q :=
  ⟨⌊Int.fract x * (S.Q:ℝ)⌋₊,by
    have hp : 0 < (S.Q:ℝ) := Nat.cast_pos.mpr S.Q_pos
    exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hp.le)).mpr
      (mul_lt_of_lt_one_left hp (Int.fract_lt_one x))⟩

def coord (r : Fin S.Q) := (r.val : ℝ) / S.Q

lemma snap_error (x : ℝ) :
    |x - (S.coord (S.snap x) + ⌊x⌋)| ≤ 1/(S.Q:ℝ) := by
  have hp : 0 < (S.Q:ℝ) := Nat.cast_pos.mpr S.Q_pos
  have h1 := Nat.floor_le (mul_nonneg (Int.fract_nonneg x) hp.le)
  have h2 := Nat.lt_floor_add_one (Int.fract x * (S.Q:ℝ))
  rw [add_comm,← sub_sub,Int.self_sub_floor,coord,snap]
  apply abs_le.mpr
  dsimp only
  constructor
  · have h0 := (div_le_iff₀ hp).mpr h1
    linarith [show 0 ≤ 1/(S.Q:ℝ) by positivity]
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
    linarith

def meshPoint (m : S.Mesh) : Point := (S.coord m.1,S.coord m.2.1,S.coord m.2.2)
def roundPoint (x : Point) : S.Mesh := (S.snap x.1,S.snap x.2.1,S.snap x.2.2)

def linear (a : Coeff) (x : Point) := (a.1:ℝ)*x.1 + a.2.1*x.2.1 + a.2.2*x.2.2
def sine (a : Coeff) (x : Point) := Real.sin (2*π*linear a x)

def smallDigits (a : Coeff) :=
  |(a.1:ℝ)| ≤ 2*5^S.d ∧ |(a.2.1:ℝ)| ≤ 2*5^S.d ∧ |(a.2.2:ℝ)| ≤ 2*5^S.d

private lemma mesh_size : 8*(3*(2*(5:ℝ)^S.d*(1/S.Q))) ≤ 1/(4*S.N) := by
  have hp := S.real_pos
  have hu : (5:ℝ)^S.d ≤ 5*(S.N:ℝ)^2000 := S.d_power.2.le
  have hn : (960:ℝ) ≤ (S.N:ℝ)^3 :=
    (show (960:ℝ) ≤ 64^3 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) S.real_large _)
  rw [Q,Nat.cast_pow]
  calc
    _ ≤ 8*(3*(2*(5*(S.N:ℝ)^2000)*(1/(S.N:ℝ)^2004))) := by gcongr
    _ = 240/(S.N:ℝ)^4 := by field_simp; ring
    _ ≤ _ := by field_simp; linarith

lemma sine_error (x : Point) {a : Coeff} (ha : S.smallDigits a) :
    |sine a x - sine a (S.meshPoint (S.roundPoint x))| ≤ 1/(4*S.N) := by
  let n : ℤ := a.1*⌊x.1⌋ + a.2.1*⌊x.2.1⌋ + a.2.2*⌊x.2.2⌋
  let K := 2*(5:ℝ)^S.d*(1/S.Q)
  have hb (b : ℤ) (u : ℝ) (hu : |(b:ℝ)| ≤ 2*5^S.d) :
      |(b:ℝ)*(u-(S.coord (S.snap u)+⌊u⌋))| ≤ K := by
    rw [abs_mul]
    exact mul_le_mul hu (S.snap_error _) (abs_nonneg _) (by positivity)
  have he : linear a x - (linear a (S.meshPoint (S.roundPoint x)) + n) =
      (a.1:ℝ)*(x.1-(S.coord (S.snap x.1)+⌊x.1⌋)) +
      (a.2.1:ℝ)*(x.2.1-(S.coord (S.snap x.2.1)+⌊x.2.1⌋)) +
      (a.2.2:ℝ)*(x.2.2-(S.coord (S.snap x.2.2)+⌊x.2.2⌋)) := by
    simp only [linear,meshPoint,roundPoint,n,Int.cast_add,Int.cast_mul]
    ring
  have hc : |linear a x - (linear a (S.meshPoint (S.roundPoint x)) + n)| ≤ 3*K := by
    rw [he,show 3*K = K+K+K by ring]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hb _ _ ha.1) (hb _ _ ha.2.1))) (hb _ _ ha.2.2))
  rw [sine,sine,← Real.sin_add_int_mul_two_pi (2*π*linear a (S.meshPoint (S.roundPoint x))) n]
  apply (Real.abs_sin_sub_sin_le _ _).trans
  rw [mul_comm (n:ℝ),← mul_add,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact (mul_le_mul (by linarith [Real.pi_lt_four] : 2*π ≤ 8) hc
    (abs_nonneg _) (by norm_num)).trans S.mesh_size

def vector : ∀ ℓ, ZMod (S.n ℓ) → Coeff
  | 0,i => (S.digit 0 i 0,0,0)
  | 1,i => (S.digit 0 (S.parent 0 i) 0,S.digit 1 i 0,0)
  | 2,i => (S.digit 0 (S.parent 0 (S.parent 1 i)) 0,S.digit 1 (S.parent 1 i) 0,
            S.digit 2 i 0)
  | _+3,_ => (0,0,0)

lemma vector_small (ℓ : ℕ) (i : ZMod (S.n ℓ)) : S.smallDigits (S.vector ℓ i) := by
  have hz : |((0:ℤ):ℝ)| ≤ 2*5^S.d := by rw [Int.cast_zero,abs_zero]; positivity
  match ℓ with
  | 0 => exact ⟨S.digit_bound _ _ _,hz,hz⟩
  | 1 => exact ⟨S.digit_bound _ _ _,S.digit_bound _ _ _,hz⟩
  | 2 => exact ⟨S.digit_bound _ _ _,S.digit_bound _ _ _,S.digit_bound _ _ _⟩
  | _+3 => exact ⟨hz,hz,hz⟩

def point (θ : ℝ) : Point := (θ,5^S.D 0*θ,5^S.D 1*θ)

lemma vector_exact {ℓ : ℕ} (hℓ : ℓ ≤ 2) (i : ZMod (S.n ℓ)) (θ : ℝ) :
    sine (S.vector ℓ i) (S.point θ) = Real.sin (2*π*S.seed ℓ i*θ) := by
  interval_cases ℓ <;>
    simp only [sine,linear,point,vector,seed_step,show ∀ i, S.seed 0 i = S.digit 0 i 0
      from fun _ => rfl,Int.cast_zero,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] <;>
    congr 1 <;> ring

end SectionFive.Scale
