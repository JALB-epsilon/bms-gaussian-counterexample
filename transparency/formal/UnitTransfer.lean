import DensityRealization
import SiteReadiness

/-!
# Lemma 6.1 for arbitrary 5-adic unit arguments

The contribution of the layer is the Haar integral in (4.1) with
density equal to the corresponding summand in the construction.
The depth index n in Lean is one less than the depth in the paper.
-/
noncomputable section
open MeasureTheory UnitHaar UnitDensity SparseSpectrum SectionSix RieszDigits
open AtomicMellin (Sites Units₅ representative chi rho)
open scoped AtomicMellin Padic
namespace UnitTransfer

def representativeAt (d : ℕ) (y : Units₅) : Sites 5 :=
  ⟨representative (d-1) y, PoissonLaw.representative_unit _ _⟩

def matchesAt (k : ℕ) (y : Units₅) (x : Sites 5) : Prop :=
  PadicInt.toZModPow k y.val = (x.val : ZMod (5^k))

open Classical in
def multiplier (n : ℕ) (y : Units₅) (x : Sites 5) : ℝ :=
  if matchesAt (n+1) y x then 1 else if matchesAt n y x then -(1/4) else 0

def coefficient (J : ℝ) (H e q : ℕ) (y : Units₅) (x : Sites 5) : ℝ :=
  (∑ j ∈ Finset.range q, weight J H e j * multiplier (depthAt H e j) y x) / mass J H e q

def termAt (J : ℝ) (y : Units₅) (f : Layer) (n : ℕ) : ℂ :=
  (↑(rho 5 J ^ n) : ℂ) * ∫ u : Units₅, (1 - chi (n+1) (y.val * u.val)) * f u ∂omega

def incrementAt (J : ℝ) (y : Units₅) (f : Layer) : ℂ :=
  ∑' n, termAt J y f n

private lemma project {d k : ℕ} (hk : k ≤ d) (y : Units₅) :
    ((representativeAt d y).val : ZMod (5^k)) = PadicInt.toZModPow k y.val := by
  cases k with
  | zero => exact Subsingleton.elim (α := ZMod 1) _ _
  | succ n =>
    change (representative (d-1) y : ZMod (5^(n+1))) = _
    rw [PoissonLaw.representative_cast (show n ≤ d-1 by omega),
      representative,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma matches_iff {d k : ℕ} (hk : k ≤ d) (y : Units₅) (x : Sites 5) :
    matchesAt k y x ↔ agree k (representativeAt d y) x := by
  rw [matchesAt, ← project hk, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub, agree,
    Nat.cast_pow, Nat.cast_ofNat]

private lemma multiplier_eq {d n : ℕ} (hn : n+1 ≤ d) (y : Units₅) (x : Sites 5) :
    multiplier n y x = κ n (representativeAt d y) x := by
  simp only [multiplier, matches_iff hn, matches_iff (show n ≤ d by omega),
    κ, kernel, agree]
  split_ifs <;> norm_num

lemma coefficient_eq {H e q : ℕ} (hH : 2 ≤ H) (J : ℝ) (y : Units₅) (x : Sites 5) :
    coefficient J H e q y x = RieszDigits.average J H e q (representativeAt (H+(q-1)*e) y) x := by
  unfold coefficient RieszDigits.average
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [multiplier_eq (depth_le j (Finset.mem_range.mp hj) hH)]

private lemma term_eq {n d : ℕ} (hn : n+1 ≤ d) (J : ℝ) (y : Units₅) (f : Layer) :
    termAt J y f n = contribution J (representativeAt d y) f n := by
  have h (u : Units₅) : char n (representativeAt d y).val u = chi (n+1) (y.val * u.val) := by
    rw [char,PoissonLaw.character_site,AtomicMellin.character_eq_chi,chi,chi,
      map_mul,map_mul,map_intCast,project hn]
  simp only [termAt,contribution,h]

private lemma contrib_sum {ι : Type*} (J : ℝ) (m : Sites 5) (n : ℕ)
    (t : Finset ι) (z : ι → ℂ) (F : ι → Layer) (hc : ∀ i, Continuous (F i)) :
    contribution J m (fun u => ∑ i ∈ t, z i * F i u) n =
      ∑ i ∈ t, z i * contribution J m (F i) n := by
  have h (u : Units₅) : (1-char n m.val u) * (∑ i ∈ t, z i * F i u) =
      ∑ i ∈ t, z i * ((1-char n m.val u) * F i u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [contribution,h]
  rw [integral_finset_sum _ (fun i _ =>
    (UnitDensity.integrable (weighted_continuous m n (hc i))).const_mul (z i)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [integral_const_mul (z i) (fun u => (1-char n m.val u) * F i u),mul_left_comm]
  rfl

private lemma poly_zero {ι : Type*} [Fintype ι] (J : ℝ) (m : Sites 5) {n k : ℕ}
    (hk : 0 < k) (hn : k < n) (a : ι → Sites 5) (c : ι → ℂ) :
    contribution J m (poly k a c) n = 0 := by
  unfold poly
  rw [contrib_sum J m n Finset.univ c (fun i => char k (-(a i).val))
      (fun _ => char_continuous _ _)]
  exact Finset.sum_eq_zero fun i _ => by
    rw [char_contribution J m (a i) k hk n,if_neg hn.ne',mul_zero]

variable {ι : Type*} [Fintype ι] {a : ι → Sites 5} {M d : ℝ} {H e q : ℕ}
variable (b : Blocks a M d H e)

private lemma layer_zero (J : ℝ) (m : Sites 5) (A : ι → ℂ) (γ : ℝ)
    {n : ℕ} (hn : H+(q-1)*e ≤ n) : contribution J m (b.layer A q γ) n = 0 := by
  unfold Blocks.layer
  rw [contrib_sum J m n (Finset.range q) (fun _ => (γ:ℂ))
      (b.batch A) (b.batch_continuous A)]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := depth_le j (Finset.mem_range.mp hj) b.depth (e:=e)
  unfold Blocks.batch
  rw [poly_zero J m (b.depth_pos j) (Nat.lt_of_succ_le (hj'.trans hn)),mul_zero]

theorem layer_terms (J : ℝ) (y : Units₅) (A : ι → ℂ) (q : ℕ) (γ : ℝ) :
    termAt J y (b.layer A q γ) =
      contribution J (representativeAt (H+(q-1)*e) y) (b.layer A q γ) := by
  funext n
  rcases lt_or_ge n (H+(q-1)*e) with hn | hn
  · exact term_eq hn _ _ _
  rw [term_eq (le_refl (n+1)),layer_zero b _ _ _ _ hn,layer_zero b _ _ _ _ hn]

theorem layer_transfer (J : ℝ) (y : Units₅) (A : ι → ℂ) (q : ℕ) (γ : ℝ) :
    incrementAt J y (b.layer A q γ) =
      increment J (representativeAt (H+(q-1)*e) y) (b.layer A q γ) := by
  rw [incrementAt,increment,layer_terms b]

theorem early_unit (B₀ : Blocks (both a) M d H e) {B : ι × Bool → ℂ} {J R : ℝ}
    (hJ : 0 < J) (hq : 0 < q) (hn : ∀ i, ‖B i‖ ≤ R)
    (hs : R ≤ Blocks.scale J H e q) (hzq : (q:ℝ)/16 ≤ Blocks.scale J H e q)
    (y : Units₅) (i : ι × Bool) (hy : matchesAt (H-1) y (both a i)) :
    let c := coefficient J H e q y (both a i)
    Summable (termAt J y (B₀.early J q B)) ∧ -(1/4) ≤ c ∧ c ≤ 1 ∧
    ‖incrementAt J y (B₀.early J q B) - (c:ℂ) * B i‖ ≤ (1-c) * (16 * R^2 / q) ∧
    (matchesAt (H+(q-1)*e) y (both a i) → incrementAt J y (B₀.early J q B) = B i) := by
  dsimp only
  rw [coefficient_eq B₀.depth, Blocks.early, layer_transfer, layer_terms]
  let m := representativeAt (H+(q-1)*e) y
  have hm : agree (H-1) m (both a i) := (matches_iff (d:=H+(q-1)*e) (by omega) y _).mp hy
  have hav := average_bounds J H e hq m (both a i)
  let z := Blocks.scale J H e q
  let A := fun i => B i / (z:ℂ)
  have hz : 0 < z := Blocks.scale_pos J H e hq
  have hA : ∀ i, ‖A i‖ ≤ R/z := by
    intro j
    rw [show A j = B j / (z:ℂ) from rfl,norm_div,Complex.norm_of_nonneg hz.le]
    exact div_le_div_of_nonneg_right (hn j) hz.le
  have hr := (div_le_one hz).mpr hs
  have he : (1/8:ℝ) * mass J H e q * (R/z)^2 = R^2/z := by
    change z * (R/z)^2 = _
    field_simp
  have hc : ∀ j, (↑((1/8:ℝ) * mass J H e q):ℂ) * A j = B j :=
    fun j => mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')
  refine ⟨contribution_summable hJ m (B₀.layer_continuous _ _ _), hav.1,hav.2, ?_, ?_⟩
  · have ht := B₀.layer_partial hJ m hq (by norm_num : (0:ℝ) ≤ 1/8) i hA hr hm
    rw [hc,he] at ht
    apply ht.trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hav.2)
    have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
    rw [div_le_div_iff₀ hz hq']
    change (q:ℝ)/16 ≤ z at hzq
    nlinarith only [mul_le_mul_of_nonneg_left hzq (sq_nonneg R)]
  · intro hy'
    have ht := (matches_iff (le_refl (H+(q-1)*e)) y _).mp hy'
    exact (B₀.layer_core hJ m _ _ i ht).trans (hc _)

def maxChange (S : SectionFive.Scale) (s : S.Signs) (J : ℝ) (δ : S.Shift) (ℓ : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun r : ZMod (S.n ℓ) => ‖S.rateChange s J δ ℓ (r,true)‖)

/-- The first three density layers satisfy Lemma 6.1 on the entire unit group.
The error constant 16 and the threshold are uniform in the input array. -/
theorem lemma6_1 : ∃ N₀ : ℕ, ∀ S : SectionFive.Scale, N₀ ≤ S.N →
    ∀ (s : S.Signs) (J : ℝ), (S.N:ℝ)^200 ≤ J → ∀ δ : S.Shift, S.Admissible δ →
    ∀ ℓ : ℕ, ℓ ≤ 2 → ∀ (r : ZMod (S.n ℓ)) (y : Units₅),
      matchesAt (S.H ℓ - 1) y ((S.tree s).site ℓ r) →
      let c := coefficient J (S.H ℓ) S.e (S.q ℓ) y ((S.tree s).site ℓ r)
      let B := S.rateChange s J δ ℓ (r,true)
      let f := S.layerArray s J δ ℓ
      Summable (termAt J y f) ∧ -(1/4) ≤ c ∧ c ≤ 1 ∧
      ‖incrementAt J y f - (c:ℂ) * B‖ ≤ (1-c) * (16 * (maxChange S s J δ ℓ)^2 / S.q ℓ) ∧
      (matchesAt (S.D ℓ) y ((S.tree s).site ℓ r) → incrementAt J y f = B) := by
  obtain ⟨Nr, hr⟩ := SectionFive.Scale.eventually_ready
  obtain ⟨Nv, hv⟩ := SectionFive.Scale.eventually_largeDensity
  refine ⟨Nr+Nv,?_⟩
  intro S hS s J hJ δ hd ℓ hℓ r y hy
  have h : S.DensityInputs J δ := ⟨hr S (by omega), hv S (by omega), hJ, hd⟩
  have hp (i : ZMod (S.n ℓ)) : ‖S.rateChange s J δ ℓ (i,true)‖ ≤ maxChange S s J δ ℓ :=
    Finset.le_sup' (fun j : ZMod (S.n ℓ) => ‖S.rateChange s J δ ℓ (j,true)‖) (Finset.mem_univ i)
  have hn (i : ZMod (S.n ℓ) × Bool) : ‖S.rateChange s J δ ℓ i‖ ≤ maxChange S s J δ ℓ := by
    rcases i with ⟨i,_|_⟩
    · rw [S.rateChange_flip,Complex.norm_conj]
      exact hp i
    exact hp i
  have hs : maxChange S s J δ ℓ ≤ Blocks.scale J (S.H ℓ) S.e (S.q ℓ) := by
    apply le_trans _ (h.radius_le hℓ)
    exact Finset.sup'_le _ _ (fun i _ => h.early_size s hℓ (i,true))
  dsimp only
  rw [S.D_eq,SectionFive.Scale.layerArray,SectionFive.Scale.layers,dif_pos hℓ]
  exact early_unit (S.blocks s ℓ hℓ) h.J_pos (S.q_pos ℓ) hn hs (h.scale_lower hℓ) y (r,true) hy

#print axioms layer_transfer
#print axioms early_unit
#print axioms lemma6_1
end UnitTransfer
