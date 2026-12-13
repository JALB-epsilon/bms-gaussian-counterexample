import CyclicCutoff

/-!
# Restriction of the cyclic cutoff to five-adic units

This file indexes the remaining frequencies by their unique short
integer representatives. The plateau preserves every prescribed site.
Absolute summability of the cutoff kernel controls the whole layer,
including the projection that removes multiples of five.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity SparseSpectrum
open AtomicMellin (Sites rho Units₅)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace CyclicModes

variable {n : ℕ} {M J : ℝ}

def InBand (M : ℝ) (k : Residue n) : Prop :=
  M/10 < |(k.valMinAbs:ℝ)| ∧ |(k.valMinAbs:ℝ)| < 2*M ∧ ¬5 ∣ k.valMinAbs

instance bandDecidable (M : ℝ) (k : Residue n) : Decidable (InBand M k) := by
  unfold InBand
  infer_instance

abbrev Band (M : ℝ) (n : ℕ) := {k : Residue n // InBand M k}

def label (k : Band M n) : Sites 5 := ⟨k.1.valMinAbs,k.2.2.2⟩

lemma label_injective : Function.Injective (label (M:=M) (n:=n)) := by
  intro k m h
  exact Subtype.ext (ZMod.injective_valMinAbs (congrArg Subtype.val h))

lemma label_isolated (h : 4*M < (5:ℝ)^n) : Isolated n (label (M:=M) (n:=n)) := by
  intro i j he
  by_contra hu
  have hl := he.abs_large (Function.Injective.ne label_injective hu)
  change (5:ℝ)^n ≤ |(i.1.valMinAbs:ℝ) - (j.1.valMinAbs:ℝ)| at hl
  linarith [abs_sub (i.1.valMinAbs:ℝ) (j.1.valMinAbs:ℝ),i.2.2.1,j.2.2.1]

lemma band_small (h : 4*M < (5:ℝ)^n) (m : Sites 5) (hm : |(m.val:ℝ)| < M/10) (k : Band M n) :
    ¬agree n m (label k) := by
  intro he
  have hne : m ≠ label k := by
    intro he
    subst m
    exact hm.not_ge k.2.1.le
  have hl := he.abs_large hne
  change (5:ℝ)^n ≤ |(m.val:ℝ) - (k.1.valMinAbs:ℝ)| at hl
  linarith [abs_sub (m.val:ℝ) (k.1.valMinAbs:ℝ),k.2.2.1,abs_nonneg (m.val:ℝ)]

lemma room (h : 4*M < (5:ℝ)^n) : 4*M < ((5^(n+1):ℕ):ℝ) := by
  push_cast
  rw [pow_succ]
  linarith [show 0 < (5:ℝ)^n by positivity]

lemma short_rep (h : 4*M < (5:ℝ)^n) (m : ℤ) (hm : |(m:ℝ)| < 2*M) :
    (m : Residue n).valMinAbs = m := by
  rw [ZMod.valMinAbs_spec]
  have hl : |(m:ℝ) * 2| < ((5^(n+1):ℕ):ℝ) := by
    rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith [room h]
  exact ⟨rfl,by exact_mod_cast (abs_lt.mp hl).1, by exact_mod_cast (abs_lt.mp hl).2.le⟩

lemma contains (h : 4*M < (5:ℝ)^n) (a : Sites 5) (ha : M/6 ≤ |(a.val:ℝ)|)
    (hb : |(a.val:ℝ)| ≤ 3*M/2) (hp : 0 < M) : ∃ k : Band M n, label k = a := by
  have he := short_rep h a.val (by linarith)
  have hx : InBand M (a.val:Residue n) := by
    rw [InBand,he]
    exact ⟨by linarith,by linarith,a.property⟩
  exact ⟨⟨_,hx⟩,Subtype.ext he⟩

namespace Cutoff
variable (s : Cutoff M)

def filtered (f : Residue n → ℂ) (k : Band M n) :=
  (s.transfer (label k).val:ℂ) * coeff f (label k).val

def smooth (f : Residue n → ℂ) : Layer :=
  poly n label (s.filtered f)

theorem representation (h : 4*M < (5:ℝ)^n) (f : Residue n → ℂ) (u : Units₅) :
    s.smooth f u = synth (primitive (fun k => coeff (N:=5^(n+1)) s.kernel k * coeff f k))
      (proj n u) := by
  let c := fun k => coeff (N:=5^(n+1)) s.kernel k * coeff f k
  let F := fun k : Residue n => primitive c k.valMinAbs * SignedGrid.mode (-k.valMinAbs) (proj n u)
  have ht := Fintype.sum_subtype_add_sum_subtype (InBand (n:=n) M) F
  have hz : ∑ k : {k : Residue n // ¬ InBand M k}, F k = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    unfold F primitive c
    rw [s.formula (room h)]
    by_cases hd : 5 ∣ k.1.valMinAbs
    · rw [if_pos hd,zero_mul]
    have he : s.transfer k.1.valMinAbs = 0 := by
      by_contra hn
      exact k.2 ⟨(s.support hn).1,(s.support hn).2,hd⟩
    rw [if_neg hd,he,Complex.ofReal_zero,zero_mul,zero_mul]
  rw [hz,add_zero] at ht
  refine Eq.trans ?_ ht
  unfold smooth poly
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold F c primitive
  rw [if_neg k.2.2.2]
  dsimp only
  rw [s.formula (room h),mode_char]
  rfl

theorem smooth_bound (h : 4*M < (5:ℝ)^n) {f : Residue n → ℂ} {t : ℝ}
    (ht : 0 ≤ t) (hf : ∀ x, ‖f x‖ ≤ t) (u : Units₅) :
    ‖s.smooth f u‖ ≤ 40 * t := by
  rw [s.representation h,show (40:ℝ)*t = 2*(20*t) by ring]
  exact projection_bound _ _ (convolution_bound ht (s.norm_bound (room h)) hf) _

theorem smooth_real (h : 4*M < (5:ℝ)^n) {f : Residue n → ℂ}
    (hf : ∀ x, conj (f x) = f x) (u : Units₅) : conj (s.smooth f u) = s.smooth f u := by
  rw [s.representation h]
  exact projection_real _ _ (convolution_real s.real hf) _

theorem smooth_small (h : 4*M < (5:ℝ)^n) (f : Residue n → ℂ) (hJ : 0 < J) (hn : 0 < n)
    (m : Sites 5) (hm : |(m.val:ℝ)| < M/10) : increment J m (s.smooth f) = 0 :=
  at_miss hJ hn _ m (band_small h m hm)

theorem smooth_match (h : 4*M < (5:ℝ)^n) (f : Residue n → ℂ) (hJ : 0 < J) (hn : 0 < n)
    (m a : Sites 5) (ha : M/6 ≤ |(a.val:ℝ)|) (hb : |(a.val:ℝ)| ≤ 3*M/2) (hp : 0 < M)
    (hm : agree n m a) :
    increment J m (s.smooth f) =
      coeff f a.val * (-(↑(rho 5 J ^ n) : ℂ) * UnitHaar.kernel n (m.val-a.val)) := by
  obtain ⟨k,hk⟩ := contains h a ha hb hp
  subst a
  rw [smooth,(label_isolated h).at_match hJ hn _ _ k hm,filtered,
    s.plateau ha hb,Complex.ofReal_one,one_mul]

theorem smooth_continuous_coeff {X : Type*} [TopologicalSpace X] {f : X → Residue n → ℂ}
    (hJ : 0 < J) (hn : 0 < n) (m : Sites 5) (hc : ∀ x, Continuous (fun z => f z x)) :
    Continuous (fun z => increment J m (s.smooth (f z))) :=
  poly_continuous_coeff n label (c:=fun z => s.filtered (f z))
    (fun _ => continuous_const.mul (coeff_continuous hc _)) hJ hn m

#print axioms smooth_bound
#print axioms smooth_real
#print axioms smooth_small
#print axioms smooth_match
end Cutoff
end CyclicModes
