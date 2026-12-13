import CyclicClip

/-!
# Restoring the signed coefficients

We use the low-pass differences on the clipped real polynomial and
restore exactly the Fourier loss at both signs of every prescribed
site. All other frequencies continue to obey the clipping error bound.
-/
open Set Real Complex Filter MeasureTheory
open SectionSix UnitHaar UnitDensity SparseSpectrum
open RieszDigits (both Hermitian κ κ_cast κ_bounds)
open AtomicMellin (Sites rho Units₅)
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace CyclicModes.Late

variable {ι : Type*} [Fintype ι]
variable {n : ℕ} {M J R t : ℝ} {a : ι → Sites 5} {A B : ι × Bool → ℂ}
variable (s : Late n M a)

include s in
lemma signed_size (i : ι × Bool) :
    M/6 ≤ |((both a i).val:ℝ)| ∧ |((both a i).val:ℝ)| ≤ 3*M/2 := by
  rcases i with ⟨i,b⟩
  cases b <;> simpa [both,signed,AtomicMellin.reflect] using s.size i

include s in
lemma no_small (m : Sites 5) (hm : |(m.val:ℝ)| < M/10) (i : ι × Bool) :
    ¬agree n m (both a i) := by
  obtain ⟨k,hk⟩ := contains s.room (both a i) (s.signed_size i).1 (s.signed_size i).2 s.positive
  rw [← hk]
  exact band_small s.room m hm k

def repair (n : ℕ) (a : ι → Sites 5) (A : ι × Bool → ℂ) (t : ℝ) (i : ι × Bool) :=
  coeff (N:=5^(n+1)) (loss a A t) (both a i).val

lemma paired_repair (n : ℕ) (a : ι → Sites 5) (A : ι × Bool → ℂ) (t : ℝ) :
    Hermitian (repair n a A t) :=
  fun i => coeff_neg (N:=5^(n+1)) (loss_real a A t) (a i).val

def restored (A : ι × Bool → ℂ) (t : ℝ) : Layer :=
  fun u => (cutoff M s.large).smooth (n:=n) (clipped a A t) u +
    poly n (both a) (repair n a A t) u

theorem continuous (A : ι × Bool → ℂ) (t : ℝ) : Continuous (s.restored A t) :=
  (continuous_poly _ _ _).add (continuous_poly _ _ _)

theorem real (A : ι × Bool → ℂ) (t : ℝ) (u : Units₅) :
    conj (s.restored A t u) = s.restored A t u := by
  rw [restored,map_add,Cutoff.smooth_real _ s.room (clipped_real a A t),
    RieszDigits.paired_poly a (paired_repair n a A t),Complex.conj_ofReal]

theorem mean (A : ι × Bool → ℂ) (t : ℝ) : (∫ u, s.restored A t u ∂omega) = 0 := by
  unfold restored Cutoff.smooth
  rw [integral_add (integrable (continuous_poly _ _ _)) (integrable (continuous_poly _ _ _))]
  rw [poly_mean s.depth,poly_mean s.depth,add_zero]

theorem restored_increment (hJ : 0 < J) (m : Sites 5) (A : ι × Bool → ℂ) (t : ℝ) :
    increment J m (s.restored A t) =
    increment J m ((cutoff M s.large).smooth (n:=n) (clipped a A t)) +
    increment J m (poly n (both a) (repair n a A t)) :=
  increment_add hJ _ (continuous_poly _ _ _) (continuous_poly _ _ _)

theorem small (hJ : 0 < J) (m : Sites 5) (hm : |(m.val:ℝ)| < M/10)
    (A : ι × Bool → ℂ) (t : ℝ) : increment J m (s.restored A t) = 0 := by
  rw [s.restored_increment hJ,Cutoff.smooth_small _ s.room _ hJ s.depth m hm,
    at_miss hJ s.depth _ m (s.no_small m hm),add_zero]

theorem outer (hJ : 0 < J) (hh : Hermitian A) (t : ℝ) (i : ι × Bool)
    (m : Sites 5) (hm : agree n m (both a i)) :
    increment J m (s.restored A t) =
      (κ n m (both a i):ℂ) * ((↑(rho 5 J^n):ℂ) * A i) := by
  rw [s.restored_increment hJ,Cutoff.smooth_match _ s.room _ hJ s.depth m (both a i)
    (s.signed_size i).1 (s.signed_size i).2 s.positive hm,
    s.distinct.at_match hJ s.depth _ m i hm,repair,κ_cast]
  unfold loss
  rw [coeff_sub,raw_match s hh]
  ring

lemma cost_nonneg (p : ℕ) (R : ℝ) (ht : 0 < t) : 0 ≤ cost p R t := by unfold cost; positivity

theorem other (hJ : 0 < J) (hh : Hermitian A) (hA : ∀ i, ‖A i‖ ≤ R) (ht : 0 < t)
    (m : Sites 5) (hm : ∀ i, ¬agree n m (both a i)) :
    ‖increment J m (s.restored A t)‖ ≤ cost (Fintype.card ι) R t := by
  rw [s.restored_increment hJ,at_miss hJ s.depth _ m hm,add_zero,Cutoff.smooth]
  have he := cost_nonneg (Fintype.card ι) R ht
  refine ((label_isolated s.room).bound hJ s.depth _ m he ?_).trans
    (mul_le_of_le_one_left he (pow_le_one₀ (ReturnBridge.rho_pos J).le (ReturnBridge.rho_lt hJ).le))
  intro k hk
  have hmiss : ∀ i, ¬agree n (label k) (both a i) := fun i h => hm i (hk.trans h)
  have hc := loss_bound s hA ht (label k).val
  unfold loss at hc
  rw [coeff_sub,raw_miss hh _ hmiss,zero_sub,norm_neg] at hc
  rw [Cutoff.filtered,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((cutoff M s.large).bound _)).trans hc

theorem bound (hA : ∀ i, ‖A i‖ ≤ R) (ht : 0 < t) (u : Units₅) :
    ‖s.restored A t u‖ ≤ 40*t + 2*(Fintype.card ι:ℝ) * cost (Fintype.card ι) R t := by
  apply (norm_add_le _ _).trans
  apply add_le_add (Cutoff.smooth_bound _ s.room ht.le (clipped_bound _ _ ht.le) u)
  unfold poly
  apply (norm_sum_le _ _).trans
  have h : ∀ i, ‖repair n a A t i * char n (-(both a i).val) u‖ ≤ cost (Fintype.card ι) R t := by
    intro i
    rw [norm_mul,char_norm,mul_one]
    exact loss_bound s hA ht _
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i).trans_eq
  simp [Fintype.card_prod,mul_comm]

theorem continuous_coeff {X : Type*} [TopologicalSpace X] {A : X → ι × Bool → ℂ}
    (hJ : 0 < J) (t : ℝ) (m : Sites 5) (hc : ∀ i, Continuous (fun x => A x i)) :
    Continuous (fun x => increment J m (s.restored (A x) t)) := by
  simp_rw [s.restored_increment hJ]
  exact (Cutoff.smooth_continuous_coeff _ hJ s.depth m (clipped_continuous a hc t)).add
    (poly_continuous_coeff n (both a) (c:=fun x => repair n a (A x) t)
      (fun _ => coeff_continuous (loss_continuous a hc t) _) hJ s.depth m)

def late (J : ℝ) (B : ι × Bool → ℂ) (t : ℝ) : Layer :=
  s.restored (fun i => B i / ↑(rho 5 J ^ n)) t

theorem localized (hJ : 0 < J) (hh : Hermitian B)
    (hA : ∀ i, ‖B i / (↑(rho 5 J ^ n):ℂ)‖ ≤ R) (ht : 0 < t) :
    Localized J M (n+1) (n+1) (cost (Fintype.card ι) R t) 0 (1/4)
      (both a) B (s.late J B t) := by
  have he (i : ι × Bool) (m : Sites 5) (hm : agree n m (both a i)) :
      increment J m (s.late J B t) = (κ n m (both a i):ℂ) * B i := by
    rw [late,s.outer hJ (hh.div _) t i m hm,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pow_pos (ReturnBridge.rho_pos J) n).ne')]
  refine ⟨s.continuous _ _,s.real _ _,s.mean _ _,fun m hm => s.small hJ m hm _ _,?_,?_,?_⟩
  · intro i m hm
    rw [he i m (hm.weaken (Nat.le_succ _)),κ_cast,kernel_one hm,one_mul]
  · intro i m hm
    obtain ⟨hl,hu⟩ := κ_bounds n m (both a i)
    exact ⟨_,hl,hl,hu,by rw [he i m hm,sub_self,norm_zero,mul_zero]⟩
  exact fun m hm => s.other hJ (hh.div _) hA ht m hm

#print axioms bound
#print axioms continuous_coeff
#print axioms localized
end CyclicModes.Late
