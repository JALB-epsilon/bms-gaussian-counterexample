import RieszResponse

/-!
# The real factors of the Riesz product

Pairing a site with its reflection gives twice the real part.
The leading imaginary coefficient then costs only the sine sum.
Taking t=0 gives the elementary estimate for the initial level.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity RieszDigits SparseSpectrum AbsoluteMoment.Atomic
open AtomicMellin (Sites rho Units₅)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace RieszDigits

variable {ι : Type*} [Fintype ι]

def both (a : ι → Sites 5) (i : ι × Bool) := signed (a i.1) i.2

lemma char_im (n : ℕ) (m : ℤ) (u : Units₅) :
    (char n (-m) u).im = - Real.sin (2*π*m * fiveRep (PoissonLaw.jump n u)) := by
  rw [char,FiveConvolution.character,phase,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im,
    Int.cast_neg,mul_neg,neg_mul,Real.sin_neg]

def sineBound (a : ι → Sites 5) (S : ℝ) : Prop :=
  ∀ θ : ℝ, |∑ i, Real.sin (2*π*(a i).val*θ)| ≤ S

def Hermitian (B : ι × Bool → ℂ) : Prop := ∀ i, B (i,false) = conj (B (i,true))

omit [Fintype ι] in
lemma Hermitian.div {B : ι × Bool → ℂ} (hh : Hermitian B) (z : ℝ) :
    Hermitian (fun i => B i / z) := by
  intro i
  simp [hh i]

lemma paired_poly (a : ι → Sites 5) {B : ι × Bool → ℂ} (hh : Hermitian B) (n : ℕ)
    (u : Units₅) :
    poly n (both a) B u =
      ↑(2 * (∑ i, B (i,true) * char n (-(a i).val) u).re : ℝ) := by
  rw [poly,Fintype.sum_prod_type,Complex.re_sum,Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,hh i]
  change B (i,true) * char n (-(a i).val) u +
    conj (B (i,true)) * char n (-(-(a i).val)) u = _
  rw [← char_conj n (-(a i).val), ← map_mul, Complex.add_conj, Complex.ofReal_mul,Complex.ofReal_ofNat]

lemma sine_estimate {a : ι → Sites 5} {S t δ : ℝ} {B : ι × Bool → ℂ}
    (hs : sineBound a S) (hb : ∀ i, ‖B (i,true) + (t:ℂ) * I‖ ≤ δ)
    (n : ℕ) (u : Units₅) :
    (∑ i, B (i,true) * char n (-(a i).val) u).re ≤ |t| * S + (Fintype.card ι : ℝ) * δ := by
  let F := fun i => (B (i,true) + (t:ℂ) * I) * char n (-(a i).val) u
  have he : (∑ i, B (i,true) * char n (-(a i).val) u).re =
      -t * (∑ i, Real.sin (2*π*(a i).val * fiveRep (PoissonLaw.jump n u))) + (∑ i, F i).re := by
    rw [Complex.re_sum,Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F,add_mul,add_re,Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re,Complex.ofReal_im, char_im]
    ring
  rw [he]
  apply add_le_add
  · apply le_trans (le_abs_self _)
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left (hs _) (abs_nonneg _)
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  have ht : ∀ i, ‖F i‖ ≤ δ := by
    intro i
    unfold F
    rw [norm_mul,char_norm,mul_one]
    exact hb i
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)

theorem factor {a : ι → Sites 5} {S t δ z : ℝ} {B : ι × Bool → ℂ}
    (hh : Hermitian B) (hs : sineBound a S) (hb : ∀ i, ‖B (i,true) + (t:ℂ) * I‖ ≤ δ)
    (hz : 0 < z) (h : 2*(|t| * S + (Fintype.card ι : ℝ) * δ) ≤ z)
    (n : ℕ) (u : Units₅) :
    (poly n (both a) (fun i => B i / z) u).im = 0 ∧
    (poly n (both a) (fun i => B i / z) u).re ≤ 1 := by
  have he : poly n (both a) (fun i => B i / z) u = poly n (both a) B u / z := by
    simp [poly,Finset.sum_div,div_mul_eq_mul_div]
  rw [he,paired_poly a hh,← Complex.ofReal_div, Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨rfl,(div_le_iff₀ hz).mpr ?_⟩
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (sine_estimate hs hb n u) (by norm_num : (0:ℝ)≤2)).trans h

lemma trivial_sine (a : ι → Sites 5) : sineBound a (Fintype.card ι) := by
  intro θ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => Real.abs_sin_le_one (2*π*(a i).val*θ))

theorem base_factor {a : ι → Sites 5} {δ z : ℝ} {B : ι × Bool → ℂ}
    (hh : Hermitian B) (hb : ∀ i, ‖B (i,true)‖ ≤ δ)
    (hz : 0 < z) (h : 2*((Fintype.card ι : ℝ) * δ) ≤ z)
    (n : ℕ) (u : Units₅) :
    (poly n (both a) (fun i => B i / z) u).im = 0 ∧
    (poly n (both a) (fun i => B i / z) u).re ≤ 1 :=
  factor (t:=0) hh (trivial_sine a) (by simpa using hb) hz (by simpa using h) n u

#print axioms factor
#print axioms base_factor
end RieszDigits
