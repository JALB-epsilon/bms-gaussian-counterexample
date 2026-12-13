import NineAnalytic
import SectionTen

/-!
# Samples on the disjoint residue classes

The sign, integer grid point and level form a single index. Both signs use
the same grid. Their multipliers are complex conjugates.
-/

namespace SectionNine

open MeasureTheory Filter Set
open scoped Topology Real FourierTransform ComplexConjugate
noncomputable section
open AtomicMellin (Sites Units₅ step step_pos padicZ reflect rho)
open ContinuousMellin (Site Samples)
open Metric
open scoped AtomicMellin

abbrev Node (n : ℕ → ℕ) := Σ ℓ : ℕ, ZMod (n ℓ) × Bool

def flip {n : ℕ → ℕ} (i : Node n) : Node n := ⟨i.1,i.2.1,!i.2.2⟩

def sign (s : Bool) : ℝ := if s then 1 else -1

structure Scheme where
  n : ℕ → ℕ
  pos : ∀ ℓ, 0 < n ℓ
  grid : SectionTen.Grid (Node n)
  flip_eq : ∀ i, grid.flip i = flip i
  θ : Family
  smooth : ∀ ℓ, Continuous (θ ℓ)
  compact : ∀ ℓ, HasCompactSupport (θ ℓ)
  even : ∀ ℓ ξ, θ ℓ (-ξ) = θ ℓ ξ
  angle : ℕ → ℝ

def Hermitian (u : Profile) := ∀ ξ, u (-ξ) = conj (u ξ)

def Paired (d : Samples) := ∀ g m, d g (reflect 5 m) = conj (d g m)

theorem Hermitian.zero : Hermitian 0 := by intro ξ;simp

theorem Hermitian.sub {u v : Profile} (hu : Hermitian u) (hv : Hermitian v) :
    Hermitian (u-v) := by intro ξ;simp [hu ξ,hv ξ]

theorem Hermitian.inverse {u : Profile} (hu : Hermitian u) (y : ℝ) :
    conj (MellinSampling.inverse u y) = MellinSampling.inverse u y := by
  let F (ξ : ℝ) := u ξ * Complex.exp (↑(2 * π * y * ξ) * Complex.I)
  have h (ξ : ℝ) : F (-ξ) = conj (F ξ) := by
    unfold F
    rw [hu ξ,map_mul,←Complex.exp_conj]
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I, mul_neg, Complex.ofReal_neg,neg_mul]
  unfold MellinSampling.inverse
  erw [←integral_conj (f:=F)]
  simpa only [h] using integral_neg_eq_self F volume

namespace Scheme

variable (S : Scheme) {ψ : Family} {C D R : ℝ} {u v : Profile}

instance n_ne (ℓ : ℕ) : NeZero (S.n ℓ) := ⟨(S.pos ℓ).ne'⟩

def χ (i : Node S.n) : ℂ :=
  Complex.exp (((-sign i.2.2 * S.angle i.1:ℝ):ℂ)*Complex.I)

def x (i : Node S.n) := (i.2.1.val:ℝ) / S.n i.1
def sample (u : Profile) (g : ℤ) (i : Node S.n) :=
  S.χ i * MellinSampling.inverse (part S.θ i.1 u) (g - S.x i)

open Classical in
def lift (u : Profile) (g : ℤ) (m : Site) : ℂ :=
  if h : ∃ i, S.grid.hits i m then S.sample u g (Classical.choose h) else 0

lemma lift_hit {i : Node S.n} {m : Site} (h : S.grid.hits i m)
    (u : Profile) (g : ℤ) : S.lift u g m = S.sample u g i := by
  have hex : ∃ j, S.grid.hits j m := ⟨i,h⟩
  rw [lift,dif_pos hex,S.grid.exclusive m _ _ (Classical.choose_spec hex) h]

@[simp] lemma lift_anchor (u : Profile) (g : ℤ) (i : Node S.n) :
    S.lift u g (S.grid.anchor i) = S.sample u g i :=
  S.lift_hit (by simp [SectionTen.Grid.hits]) u g

lemma lift_miss {m : Site} (h : ∀ i, ¬ S.grid.hits i m) (u : Profile) (g : ℤ) :
    S.lift u g m = 0 := by
  rw [lift,dif_neg]
  exact not_exists.mpr h

lemma flip_hit (i : Node S.n) (m : Site) :
    S.grid.hits (S.grid.flip i) (reflect 5 m) ↔ S.grid.hits i m := by
  unfold SectionTen.Grid.hits
  rw [S.grid.flip_level,S.grid.flip_anchor]
  change ((5:ℤ)^S.grid.level i ∣ -m.val - -(S.grid.anchor i).val) ↔ _
  rw [show -m.val - -(S.grid.anchor i).val = -(m.val - (S.grid.anchor i).val) by ring,dvd_neg]

@[simp] lemma χ_unit (i : Node S.n) : ‖S.χ i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma sample_norm (u : Profile) (g : ℤ) (i : Node S.n) :
    ‖S.sample u g i‖ = ‖MellinSampling.inverse (part S.θ i.1 u) (g - S.x i)‖ := by
  rw [sample,norm_mul,χ_unit,one_mul]

lemma χ_flip (i : Node S.n) : S.χ (S.grid.flip i) = conj (S.χ i) := by
  rw [S.flip_eq,χ,χ,← Complex.exp_conj]
  have he : sign (!i.2.2) = -sign i.2.2 := by cases i.2.2 <;> simp [sign]
  simp only [flip,he,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  congr 1
  ring

lemma part_hermitian (hu : Hermitian u) (ℓ : ℕ) : Hermitian (part S.θ ℓ u) := by
  intro ξ
  simp [part,cutoff,S.even,hu ξ]

lemma sample_flip (hu : Hermitian u) (g : ℤ) (i : Node S.n) :
    S.sample u g (S.grid.flip i) = conj (S.sample u g i) := by
  rw [sample,sample,map_mul,S.χ_flip,(S.part_hermitian hu _).inverse,S.flip_eq]
  rfl

theorem lift_paired (hu : Hermitian u) : Paired (S.lift u) := by
  intro g m
  by_cases h : ∃ i, S.grid.hits i m
  · obtain ⟨i,hi⟩ := h
    rw [S.lift_hit hi, S.lift_hit ((S.flip_hit i m).mpr hi),S.sample_flip hu]
  · have hn : ∀ j, ¬ S.grid.hits j (reflect 5 m) := by
      intro j
      obtain ⟨i,rfl⟩ := S.grid.flip.surjective j
      exact mt (S.flip_hit i m).mp (not_exists.mp h i)
    rw [S.lift_miss hn,S.lift_miss (not_exists.mp h),map_zero]

lemma cut_cont (ℓ : ℕ) : Continuous (cutoff S.θ ℓ) := Complex.continuous_ofReal.comp (S.smooth ℓ)
lemma cut_compact (ℓ : ℕ) : HasCompactSupport (cutoff S.θ ℓ) :=
  (S.compact ℓ).comp_left Complex.ofReal_zero

theorem sample_holo {Ω : Set ℂ} (hΩ : IsOpen Ω) (hp : Bands ψ C)
    {u : ℂ → Profile} (hc : ∀ z ∈ Ω, Bound ψ (u z) R)
    (hu : Holomorphic Ω u) (g : ℤ) (i : Node S.n) :
    DifferentiableOn ℂ (fun z => S.sample (u z) g i) Ω :=
  (analytic_sample hΩ hp hc hu (S.cut_cont _) (S.cut_compact _) _).const_mul _

theorem lift_holo {Ω : Set ℂ} (hΩ : IsOpen Ω) (hp : Bands ψ C)
    {u : ℂ → Profile} (hc : ∀ z ∈ Ω, Bound ψ (u z) R)
    (hu : Holomorphic Ω u) (g : ℤ) (m : Site) :
    DifferentiableOn ℂ (fun z => S.lift (u z) g m) Ω := by
  by_cases h : ∃ i, S.grid.hits i m
  · obtain ⟨i,hi⟩ := h
    simp only [S.lift_hit hi]
    exact S.sample_holo hΩ hp hc hu _ _
  · simp only [S.lift_miss (not_exists.mp h)]
    exact differentiableOn_const _


@[simp] theorem lift_zero : S.lift 0 = 0 := by
  funext g m
  simp [lift,sample,MellinSampling.inverse,part]

theorem sample_sub (hu : Continuous u) (hv : Continuous v) (g : ℤ) (i : Node S.n) :
    S.sample (u-v) g i = S.sample u g i - S.sample v g i := by
  have hi {w : Profile} (hw : Continuous w) :=
    MellinSampling.integrable_inverse_kernel ((S.cut_cont i.1).mul hw)
      (S.cut_compact i.1).mul_right ((g:ℝ) - S.x i)
  rw [sample,sample,sample,←mul_sub]
  congr 1
  unfold MellinSampling.inverse
  erw [←integral_sub (hi hu) (hi hv)]
  simp only [part,Pi.mul_apply,Pi.sub_apply,mul_sub,sub_mul]

theorem lift_sub (hu : Continuous u) (hv : Continuous v) :
    S.lift (u-v) = S.lift u - S.lift v := by
  funext g m
  simp only [Pi.sub_apply]
  by_cases h : ∃ i, S.grid.hits i m
  · obtain ⟨i,hi⟩ := h
    simp only [S.lift_hit hi,S.sample_sub hu hv]
  · simp [S.lift_miss (not_exists.mp h)]

end Scheme

/-- The sample estimate for one node, together with the summability
required for Fourier inversion on the residue classes. -/
structure SampleBounds (S : Scheme) (ψ : Family) (J L : ℝ) (H : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ L
  lower : ∀ ℓ, 0 ≤ H ℓ
  upper : ∀ ℓ, H ℓ ≤ 1
  summable : Summable (fun i : Node S.n => H i.1 / rho 5 J ^ S.grid.level i)
  bound : ∀ {u : Profile} {D : ℝ}, Bound ψ u D → ∀ g i,
    ‖S.sample u g i‖ ≤ L * H i.1 * D / (1+|(g:ℝ)|)^2

namespace SampleBounds

variable {S : Scheme} {ψ : Family} {J L D R r P : ℝ} {H : ℕ → ℝ} {u : Profile}

theorem global (h : SampleBounds S ψ J L H) (hu : Bound ψ u D)
    (g : ℤ) (m : Site) :
    ‖S.lift u g m‖ ≤ L * D / (1+|(g:ℝ)|)^2 := by
  by_cases hh : ∃ i, S.grid.hits i m
  · obtain ⟨i,hi⟩ := hh
    rw [S.lift_hit hi]
    apply (h.bound hu g i).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right h.nonneg (h.upper _)) hu.nonneg) (by positivity)
  · rw [S.lift_miss (not_exists.mp hh),norm_zero]
    exact div_nonneg (mul_nonneg h.nonneg hu.nonneg) (by positivity)

/-- The displacement vanishes away from the grid and has the quadratic
weights needed by the next stage of the construction. -/
theorem samplesOn {u : ℂ → Profile} (h : SampleBounds S ψ J L H)
    (hr : 0 < r) (hp : 0 ≤ P)
    (hb : ∀ z ∈ ball (0:ℂ) r, Bound ψ (u z) (P*‖z‖^2))
    (hd : ∀ (g : ℤ) m, DifferentiableOn ℂ (fun z => S.lift (u z) g m) (ball 0 r))
    (he : ∀ z ∈ ball (0:ℂ) r, u (-z) = u z)
    (hc : ∀ z : ℝ, (z:ℂ) ∈ ball 0 r → Hermitian (u z)) :
    SectionTen.SamplesOn S.grid J (fun z => S.lift (u z)) r
      (fun i => L * P * H i.1) := by
  refine ⟨hr,fun i => mul_nonneg (mul_nonneg h.nonneg hp) (h.lower _),?_,
    ?_,?_,fun g i => hd g (S.grid.anchor i),?_,?_,?_⟩
  · simpa only [mul_div_assoc] using h.summable.mul_left (L*P)
  · intro z _ g i m hi
    rw [S.lift_hit hi,S.lift_anchor]
  · intro z _ g m hm
    exact S.lift_miss hm _ _
  · intro z hz _ _
    rw [he z hz]
  · intro z hz g i
    rw [S.grid.flip_anchor]
    exact S.lift_paired (hc z hz) _ _
  · intro z hz g i
    rw [S.lift_anchor]
    exact (h.bound (hb z hz) g i).trans (le_of_eq (by rw [Int.cast_natCast];ring))

end SampleBounds

#print axioms Scheme.lift_holo
#print axioms SampleBounds.samplesOn

end
end SectionNine

