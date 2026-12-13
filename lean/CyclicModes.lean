import DensityLayer
import FejerBands
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Cyclic Fourier calculations for later density layers

The normalized coefficient uses the positive character. Synthesis
uses the negative character so a site f contributes at y=f. The
convolution and projection formulas use the full cyclic group, before
restriction to five-adic units.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity SignedGrid AbsoluteMoment.Atomic
open AtomicMellin (Sites rho Units₅)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace CyclicModes

variable {N : ℕ} [NeZero N]

def coeff (f : ZMod N → ℂ) (k : ℤ) := (∑ x, f x * mode k x) / N
def synth (c : ℤ → ℂ) (x : ZMod N) := ∑ k : ZMod N, c k.valMinAbs * mode (-k.valMinAbs) x

lemma mode_norm (k : ℤ) (x : ZMod N) : ‖mode k x‖ = 1 := by
  rw [mode_formula]
  convert Complex.norm_exp_ofReal_mul_I (2 * π * k * x.val / N) using 2
  push_cast
  congr 1
  ring

lemma mode_char (n : ℕ) (k : ℤ) (u : Units₅) : mode k (proj n u) = char n k u := by
  rw [mode_formula,char_eq_value,value,FiveConvolution.character,AbsoluteMoment.Atomic.phase,CylinderFourier.root_rep]
  push_cast
  congr 1
  ring

lemma mode_sum (k : ℤ) (x y : ZMod N) : mode k (x+y) = mode k x * mode k y := by
  rw [mode,mode,mode,mul_add,AddChar.map_add_eq_mul]

lemma mode_sub (k : ℤ) (x y : ZMod N) : mode k (x-y) = mode k x * mode (-k) y := by
  rw [mode,mode,mode,mul_sub,Int.cast_neg,neg_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]

lemma mode_swap (x k : ZMod N) : mode k.valMinAbs x = mode x.valMinAbs k := by
  rw [mode,mode,k.coe_valMinAbs,x.coe_valMinAbs,mul_comm]

lemma coeff_bound (f : ZMod N → ℂ) (k : ℤ) :
    ‖coeff f k‖ ≤ (∑ x, ‖f x‖) / (N:ℝ) := by
  rw [coeff,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sum_le _ _).trans_eq (by simp [mode_norm])

lemma coeff_sub (f g : ZMod N → ℂ) (k : ℤ) :
    coeff (fun x => f x - g x) k = coeff f k - coeff g k := by
  simp only [coeff,sub_mul,Finset.sum_sub_distrib,sub_div]

lemma coeff_neg {f : ZMod N → ℂ} (h : ∀ x, conj (f x) = f x) (k : ℤ) :
    coeff f (-k) = conj (coeff f k) := by
  simp only [coeff,map_div₀,map_sum,map_mul,h,mode_neg,map_natCast]

lemma coeff_continuous {X : Type*} [TopologicalSpace X] {f : X → ZMod N → ℂ}
    (h : ∀ x, Continuous (fun z => f z x)) (k : ℤ) : Continuous (fun z => coeff (f z) k) := by
  exact (continuous_finset_sum _ (fun x _ => (h x).mul continuous_const)).div_const _

theorem inversion (f : ZMod N → ℂ) (y : ZMod N) : synth (coeff f) y = f y := by
  simp only [synth, coeff, div_mul_eq_mul_div, Finset.sum_mul,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← mode_sub,mode_swap (_-y),← Finset.mul_sum,
    mean_mode,← ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.coe_valMinAbs,
    sub_eq_zero, mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne N)

theorem convolution (g f : ZMod N → ℂ) (y : ZMod N) :
    synth (fun k => coeff g k * coeff f k) y = (∑ x, f x * g (y-x)) / N := by
  conv_rhs => enter [1,2,x,2]; rw [← inversion g (y-x)]
  unfold synth
  simp only [Finset.mul_sum,mode_sub,neg_neg]
  rw [Finset.sum_comm]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => enter [1,2]; unfold coeff
  rw [← mul_div_assoc,div_mul_eq_mul_div,Finset.mul_sum,Finset.sum_mul]
  refine congrArg (fun z : ℂ => z / ↑N) (Finset.sum_congr rfl fun x _ => ?_)
  ring

theorem convolution_bound {g f : ZMod N → ℂ} {C t : ℝ}
    (ht : 0 ≤ t) (hg : (∑ x, ‖g x‖) ≤ N * C) (hf : ∀ x, ‖f x‖ ≤ t) (y : ZMod N) :
    ‖synth (fun k => coeff g k * coeff f k) y‖ ≤ C * t := by
  rw [convolution,norm_div,Complex.norm_natCast,div_le_iff₀
    (Nat.cast_pos.mpr (NeZero.pos N) : (0:ℝ)<N)]
  calc
    _ ≤ ∑ x, ‖f x * g (y-x)‖ := norm_sum_le _ _
    _ ≤ ∑ x, t * ‖g (y-x)‖ := Finset.sum_le_sum fun x _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)
    _ = t * ∑ x, ‖g x‖ := by
      rw [← Finset.mul_sum]
      exact congrArg (t * ·) ((Equiv.subLeft y).sum_comp (fun x => ‖g x‖))
    _ ≤ t * (N * C) := mul_le_mul_of_nonneg_left hg ht
    _ = _ := by ring

theorem convolution_real {g f : ZMod N → ℂ} (hg : ∀ x, conj (g x) = g x)
    (hf : ∀ x, conj (f x) = f x) (y : ZMod N) :
    conj (synth (fun k => coeff g k * coeff f k) y) =
      synth (fun k => coeff g k * coeff f k) y := by
  rw [convolution]
  simp only [map_div₀,map_sum,map_mul,hf,hg,map_natCast]


/-- Translate by the five elements of the subgroup of order five. -/
def shift (n : ℕ) (j : ZMod 5) : Residue n := ↑(j.val*5^n : ℕ)

lemma mode_shift (n : ℕ) (j : ZMod 5) (k : ℤ) : mode k (shift n j) = mode k j := by
  have hv : (shift n j).val = j.val * 5^n := by
    rw [shift,ZMod.val_natCast,Nat.mod_eq_of_lt]
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt j) (by positivity)
  rw [mode_formula,mode_formula,hv,pow_succ]
  push_cast
  congr 1
  field_simp

def primitive (c : ℤ → ℂ) (k : ℤ) := if 5 ∣ k then 0 else c k

theorem projection (n : ℕ) (c : ℤ → ℂ) (x : Residue n) :
    synth (primitive c) x = synth c x - (∑ j : ZMod 5, synth c (x + shift n j)) / 5 := by
  unfold synth
  simp only [mode_sum, ← mul_assoc]
  rw [Finset.sum_comm,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mode_shift, ← Finset.mul_sum, mean_mode, dvd_neg,
    Nat.cast_ofNat,primitive]
  split_ifs <;> ring

theorem projection_real (n : ℕ) (c : ℤ → ℂ)
    (h : ∀ x : Residue n, conj (synth c x) = synth c x) (x : Residue n) :
    conj (synth (primitive c) x) = synth (primitive c) x := by
  rw [projection]
  simp only [map_sub,map_div₀,map_sum,map_ofNat,h]

theorem projection_bound (n : ℕ) (c : ℤ → ℂ) {C : ℝ}
    (h : ∀ x : Residue n, ‖synth c x‖ ≤ C) (x : Residue n) :
    ‖synth (primitive c) x‖ ≤ 2*C := by
  rw [projection,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (h _) ?_)
  rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<5)]
  apply (norm_sum_le _ _).trans
  simpa [ZMod.card,mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h (x + shift n j))

#print axioms inversion
#print axioms convolution_bound
#print axioms projection
#print axioms projection_bound
end CyclicModes
