import CylinderFourier
import BetaBridge

/-! # Coefficients of the correction from analytic samples on residue classes -/
open Set Real Complex Filter MeasureTheory Metric
open AbsoluteMoment.Atomic AbsoluteMoment.Atomic.Construction
open FiveConvolution PoissonLaw WeightedPerturbation ReturnBridge
open AtomicMellin (Units₅ Sites padicZ rho step step_pos reflect)
open ContinuousMellin (Samples adjustedRate)
open CylinderFourier
open scoped AtomicMellin Topology ComplexConjugate
noncomputable section
namespace SectionTen
local notation "H" => FiveResidue

/-- The index enumerates all sites including both signs. -/
structure Grid (ι : Type*) where
  anchor : ι → Sites 5
  level : ι → ℕ
  pos : ∀ i, 0 < level i
  flip : ι ≃ ι
  flip_anchor : ∀ i, anchor (flip i) = reflect 5 (anchor i)
  flip_level : ∀ i, level (flip i) = level i
  exclusive : ∀ (m : Sites 5) (i j : ι),
    (5:ℤ)^level i ∣ m.val - (anchor i).val →
    (5:ℤ)^level j ∣ m.val - (anchor j).val → i = j

variable {ι : Type*}

def Grid.hits (G : Grid ι) (i : ι) (m : Sites 5) : Prop :=
  (5:ℤ)^G.level i ∣ m.val - (G.anchor i).val

/-- Section 9 input for the sampled correction. Only nonnegative scales enter
the residue law. The weight W includes the constant in the sample estimate. -/
structure SamplesOn (G : Grid ι) (J : ℝ) (D : ℂ → Samples) (r : ℝ) (W : ι → ℝ) : Prop where
  radius : 0 < r
  nonneg : ∀ i, 0 ≤ W i
  summable : Summable (fun i => W i / rho 5 J ^ G.level i)
  on_class : ∀ z ∈ ball (0:ℂ) r, ∀ (g : ℕ) i m, G.hits i m → D z g m = D z g (G.anchor i)
  outside : ∀ z ∈ ball (0:ℂ) r, ∀ (g : ℕ) m, (∀ i, ¬ G.hits i m) → D z g m = 0
  diff : ∀ (g : ℕ) i, DifferentiableOn ℂ (fun z => D z g (G.anchor i)) (ball 0 r)
  even : ∀ z ∈ ball (0:ℂ) r, ∀ (g : ℕ) i, D (-z) g (G.anchor i) = D z g (G.anchor i)
  reflect : ∀ z : ℝ, (z:ℂ) ∈ ball 0 r → ∀ (g : ℕ) i,
    D z g (G.anchor (G.flip i)) = conj (D z g (G.anchor i))
  bound : ∀ z ∈ ball (0:ℂ) r, ∀ (g : ℕ) i,
    ‖D z g (G.anchor i)‖ ≤ W i * ‖z‖^2 / (1 + |(g:ℝ)|)^2

def decay (g : ℕ) := 1 / (1 + |(g:ℝ)|)^2

lemma summable_decay : Summable decay := by
  have hs := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  refine ((summable_nat_add_iff 1).mpr hs).congr ?_
  intro g
  simp [decay, abs_of_nonneg, add_comm]

variable {η : Measure Units₅} {J r lo hi : ℝ} {D : ℂ → Samples}
  {G : Grid ι} {W : ι → ℝ}

def cost (G : Grid ι) (J : ℝ) (W : ι → ℝ) (k : ℕ × ι) :=
  decay k.1 * (W k.2 / rho 5 J ^ G.level k.2)

lemma SamplesOn.cost_nonneg (h : SamplesOn G J D r W) (k : ℕ × ι) :
    0 ≤ cost G J W k := mul_nonneg (by unfold decay; positivity)
      (div_nonneg (h.nonneg _) (pow_pos (rho_pos _) _).le)

lemma SamplesOn.cost_sum (h : SamplesOn G J D r W) : Summable (cost G J W) :=
  summable_decay.mul_of_nonneg h.summable (fun _ => by unfold decay; positivity)
    (fun i => div_nonneg (h.nonneg i) (pow_pos (rho_pos _) _).le)

lemma SamplesOn.term_bound (h : SamplesOn G J D r W) (hJ : 0 < J)
    (z : ℂ) (hz : z ∈ ball (0:ℂ) r) (k : ℕ × ι) :
    ‖(step 5 J : ℂ) * D z k.1 (G.anchor k.2)‖ * penalty J (G.level k.2) ≤
      step 5 J * ‖z‖^2 * cost G J W k := by
  have hp := step_pos (b := 5) (by decide) hJ
  have hpen := zero_le_one.trans (penalty_ge_one hJ (G.level k.2))
  rw [norm_mul, Complex.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.bound z hz k.1 k.2) hp.le) hpen).trans_eq ?_
  rw [cost, decay, penalty]
  ring

theorem SamplesOn.small_disk (h : SamplesOn G J D r W) (hJ : 0 < J) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∀ z ∈ ball (0:ℂ) r', ∀ k : ℕ × ι,
      ‖(step 5 J : ℂ) * D z k.1 (G.anchor k.2)‖ ≤ 1 := by
  have hp := step_pos (b := 5) (by decide) hJ
  have hc : Continuous (fun z : ℂ => step 5 J * ‖z‖^2 * ∑' k, cost G J W k) := by fun_prop
  have ht : ∀ᶠ z : ℂ in 𝓝 0, step 5 J * ‖z‖^2 * (∑' k, cost G J W k) ≤ 1 :=
    (hc.tendsto 0).eventually (ge_mem_nhds (by simp))
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨min δ r, lt_min hδ h.radius, min_le_right .., ?_⟩
  intro z hz k
  have hz' := ball_subset_ball (min_le_right δ r) hz
  have hh := hb (ball_subset_ball (min_le_left δ r) hz)
  exact ((le_mul_of_one_le_right (norm_nonneg _) (penalty_ge_one hJ _)).trans
    (h.term_bound hJ z hz' k)).trans
      ((mul_le_mul_of_nonneg_left (h.cost_sum.le_tsum k (fun i _ => h.cost_nonneg i))
        (by positivity)).trans hh)

/-! ## The absolutely convergent coefficient expansion -/

def bump (G : Grid ι) (J : ℝ) (D : ℂ → Samples) (z : ℂ) (k : ℕ × ι) :=
  cexp ((step 5 J : ℂ) * D z k.1 (G.anchor k.2)) - 1

def atomAt (η : Measure Units₅) (G : Grid ι) (J : ℝ) (D : ℂ → Samples)
    (z : ℂ) (k : ℕ × ι) (x : H) : ℂ :=
  bump G J D z k * resolved η J k.1 (G.level k.2) (G.anchor k.2) x

def beta (η : Measure Units₅) (G : Grid ι) (J : ℝ) (D : ℂ → Samples)
    (z : ℂ) (x : H) := ∑' k, atomAt η G J D z k x

def scaleBound (J hi : ℝ) := 2 * step 5 J * factor J hi

def constantBound (G : Grid ι) (J hi : ℝ) (W : ι → ℝ) :=
  scaleBound J hi * (∑' k, cost G J W k) + 1

structure Data (η : Measure Units₅) (G : Grid ι) (J : ℝ) (D : ℂ → Samples)
    (r r' lo hi : ℝ) (W : ι → ℝ) : Prop where
  positive : 0 < J
  bounds : CylinderBounds η lo hi
  samples : SamplesOn G J D r W
  radius : 0 < r'
  subset : r' ≤ r
  small : ∀ z ∈ ball (0:ℂ) r', ∀ k : ℕ × ι,
    ‖(step 5 J : ℂ) * D z k.1 (G.anchor k.2)‖ ≤ 1

variable {r' : ℝ} (h : Data η G J D r r' lo hi W)
include h

lemma Data.scaleBound_pos : 0 < scaleBound J hi :=
  mul_pos (mul_pos (by norm_num) (step_pos (by decide) h.positive))
    (factor_pos h.positive h.bounds.hi_pos)

lemma Data.constant_pos : 0 < constantBound G J hi W :=
  add_pos_of_nonneg_of_pos (mul_nonneg h.scaleBound_pos.le (tsum_nonneg h.samples.cost_nonneg))
    one_pos

variable [IsProbabilityMeasure η]

theorem Data.term (z : ℂ) (hz : z ∈ ball (0:ℂ) r') (k : ℕ × ι) (x : H) :
    ‖atomAt η G J D z k x‖ ≤
      scaleBound J hi * ‖z‖^2 * cost G J W k * P J x := by
  rw [atomAt, norm_mul]
  have hb := Complex.norm_exp_sub_one_le (h.small z hz k)
  have hr := resolved_bound h.bounds h.positive k.1 (G.level k.2) (G.anchor k.2) x
  have he := h.samples.term_bound h.positive z (ball_subset_ball h.subset hz) k
  have hf := factor_pos h.positive h.bounds.hi_pos
  have hx := P_pos J x
  refine (mul_le_mul hb hr (norm_nonneg _) ((norm_nonneg _).trans hb)).trans ?_
  unfold scaleBound
  convert mul_le_mul_of_nonneg_right he (show 0 ≤ 2*factor J hi*P J x by positivity) using 1
    <;> ring

theorem Data.bound (z : ℂ) (hz : z ∈ ball (0:ℂ) r') (x : H) :
    ‖beta η G J D z x‖ ≤ constantBound G J hi W * ‖z‖^2 * P J x := by
  have hu := (h.samples.cost_sum.hasSum.mul_left (scaleBound J hi * ‖z‖^2)).mul_right (P J x)
  have hs := hu.summable.of_norm_bounded (fun k => h.term z hz k x)
  refine (hs.hasSum.norm_le_of_bounded hu (fun k => h.term z hz k x)).trans ?_
  rw [constantBound, mul_right_comm (scaleBound J hi) (‖z‖^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)) (P_pos J _).le

theorem Data.diff (x : H) :
    DifferentiableOn ℂ (fun z => beta η G J D z x) (ball 0 r') := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun k z => atomAt η G J D z k x)
    ((h.samples.cost_sum.mul_left (scaleBound J hi * r'^2)).mul_right (P J x)) ?_
    isOpen_ball ?_
  · intro k
    have hd := (h.samples.diff k.1 k.2).mono (ball_subset_ball h.subset)
    exact ((((differentiableOn_const _).mul hd).cexp).sub_const _).mul_const _
  intro k z hz
  have he := h.term z hz k x
  rw [mem_ball,dist_zero_right] at hz
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le _) h.scaleBound_pos.le)
    (h.samples.cost_nonneg _)) (P_pos J _).le)

theorem Data.fourier_sum (z : ℂ) (hz : z ∈ ball (0:ℂ) r') (q : ℤ) :
    fourier (beta η G J D z) q = ∑' k : ℕ × ι, bump G J D z k *
      fourier (resolved η J k.1 (G.level k.2) (G.anchor k.2)) q := by
  have hp := h.bounds.summable_P h.positive
  have hs := (h.samples.cost_sum.mul_left (scaleBound J hi * ‖z‖^2)).mul_of_nonneg hp
    (fun i => mul_nonneg (mul_nonneg h.scaleBound_pos.le (sq_nonneg _)) (h.samples.cost_nonneg _))
    (fun x => (P_pos J x).le)
  have hu : Summable (Function.uncurry
      (fun k x => character q x * atomAt η G J D z k x)) := by
    refine hs.of_norm_bounded ?_
    rintro ⟨k,x⟩
    dsimp only [Function.uncurry]
    rw [norm_mul, character_norm, one_mul]
    exact h.term z hz k x
  unfold WeightedPerturbation.fourier beta
  simp_rw [← tsum_mul_left]
  rw [hu.tsum_comm]
  exact tsum_congr fun k => tsum_congr fun x => by rw [atomAt, mul_left_comm]

theorem Data.zero (z : ℂ) (hz : z ∈ ball (0:ℂ) r') :
    ∑' x, beta η G J D z x = 0 := by
  rw [← WeightedPerturbation.fourier_zero, h.fourier_sum z hz]
  simp_rw [resolved_zero η h.positive _ _ (G.pos _)]
  simp

omit [IsProbabilityMeasure η] in
theorem Data.even (z : ℂ) (hz : z ∈ ball (0:ℂ) r') :
    beta η G J D (-z) = beta η G J D z := by
  funext x
  refine tsum_congr fun k => ?_
  rw [atomAt, bump, h.samples.even z (ball_subset_ball h.subset hz)]
  rfl

omit [IsProbabilityMeasure η] in
theorem Data.real (z : ℝ) (hz : (z:ℂ) ∈ ball (0:ℂ) r') :
    RealRow (beta η G J D z) := by
  intro x
  let e : ℕ × ι ≃ ℕ × ι := Equiv.prodCongr (Equiv.refl _) G.flip
  rw [beta, Complex.conj_tsum]
  refine Eq.trans ?_ (e.tsum_eq (fun k => atomAt η G J D z k x))
  refine tsum_congr ?_
  rintro ⟨g,i⟩
  change conj (atomAt η G J D z (g,i) x) = atomAt η G J D z (g,G.flip i) x
  simp only [atomAt, bump, map_mul, map_sub, map_one, ← Complex.exp_conj, Complex.conj_ofReal,
    resolved_conj, G.flip_level, h.samples.reflect z (ball_subset_ball h.subset hz)]
  rw [G.flip_anchor]

theorem Data.formula (z : ℂ) (hz : z ∈ ball (0:ℂ) r') (g : ℕ) (m : Sites 5) :
    fourier (beta η G J D z) (5^g*m.val) =
    (↑(rho 5 J ^ g) : ℂ) * (adjustedRate η J (D z) g m - padicZ η J m) := by
  have hz' := ball_subset_ball h.subset hz
  rw [h.fourier_sum z hz]
  by_cases hm : ∃ i, G.hits i m
  · obtain ⟨i,hi⟩ := hm
    rw [tsum_eq_single (g,i)]
    · rw [resolved_fourier η h.positive _ _ _ (G.pos i),
        if_pos ⟨rfl,hi⟩, bump, adjustedRate, h.samples.on_class z hz' g i m hi]
      ring
    rintro ⟨k,j⟩ hj
    have hn : ¬ (g = k ∧ (5:ℤ)^G.level j ∣ m.val - (G.anchor j).val) :=
      fun hh => hj (Prod.ext hh.1.symm (G.exclusive m j i hh.2 hi))
    rw [resolved_fourier η h.positive _ _ _ (G.pos j), if_neg hn, mul_zero]
  · have hn : ∀ i, ¬ G.hits i m := not_exists.mp hm
    have hzero (k : ℕ × ι) :
        fourier (resolved η J k.1 (G.level k.2) (G.anchor k.2)) (5^g*m.val) = 0 := by
      rw [resolved_fourier η h.positive _ _ _ (G.pos k.2), if_neg (fun he => hn _ he.2)]
    simp [hzero, adjustedRate, h.samples.outside z hz' g m hn]

theorem Data.raw :
    BetaBridge.Raw η J D (beta η G J D) r' (constantBound G J hi W) :=
  ⟨h.radius,h.constant_pos,h.diff,h.bound,h.real,h.even,h.zero,h.formula⟩

omit h

theorem SamplesOn.raw (h : SamplesOn G J D r W) (hJ : 0 < J)
    (hc : CylinderBounds η lo hi) :
    ∃ r' : ℝ, BetaBridge.Raw η J D (beta η G J D) r' (constantBound G J hi W) := by
  obtain ⟨r',hr',hs,hd⟩ := h.small_disk hJ
  have hh : Data η G J D r r' lo hi W := ⟨hJ,hc,h,hr',hs,hd⟩
  exact ⟨r',hh.raw⟩

/-- Final return lemma from the harmonic equations and the analytic class samples.
There is no separate assumption on the existence of a group Fourier expansion. -/
theorem returns {j : ℕ} {lam K U : ℝ} {B : ℝ → ℝ}
    (hp : PowerData η (order j) lam K U B D) (hl : 0 < lam)
    (hm : ∃ m, (padicZ η (order j) m).im ≠ 0) (hc : CylinderBounds η lo hi)
    (hs : SamplesOn G (order j) D r W) : ReturnsLemma j := by
  obtain ⟨_,hr⟩ := hs.raw (order_pos j) hc
  exact BetaBridge.returns_of_raw hp hl hm hc hr

#print axioms SamplesOn.small_disk
#print axioms Data.bound
#print axioms Data.diff
#print axioms Data.fourier_sum
#print axioms Data.real
#print axioms Data.formula
#print axioms SamplesOn.raw
#print axioms returns
end SectionTen
