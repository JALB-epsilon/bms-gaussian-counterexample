import BandConstruction
import EightBase
import SiteBalance
import SiteReadiness

/-!
# Constructing the data for the harmonic equations

Choose one dyadic scale large enough for the displacement, error and
line estimates. The sign selection at this scale works for all later
moment indices and all trial sequences. The two frequency equations
use the same measure on the units and the same envelope. The integer and real band estimates
are supplied in CircleAssembly and NineConcrete.
-/

noncomputable section
namespace AbsoluteMoment.Atomic

open Filter MeasureTheory IntegerBands SectionNine
open SectionFive (Scale)
open SectionSeven (envelope)
open SectionEight (Small)
open Construction (order order_pos)
open scoped Topology AtomicMellin


variable {S : Scale} {D J : ℝ} {δ : S.Shift}

/-- Once N exceeds the displacement constant, the integer-band estimate
implies the admissibility bound used in the construction of the measure. -/
theorem admissible_of_small (hD : 0 ≤ D) (hN : D ≤ S.N) (hδ : Small S D δ) : S.Admissible δ := by
  have hn := S.real_pos
  have hd : D ≤ (S.N:ℝ)^8 := hN.trans (le_self_pow₀ S.N_one (by decide))
  have hc : D * (1/(S.N:ℝ)^20) ≤ 1/(S.N:ℝ)^12 := by
    rw [mul_comm D]
    apply (mul_le_mul le_rfl hd hD (by positivity)).trans_eq
    rw [show (S.N:ℝ)^20 = (S.N:ℝ)^8 * (S.N:ℝ)^12 from pow_add _ 8 12]
    field_simp
  intro ℓ r
  exact (hδ ℓ r).trans
    (mul_le_mul_of_nonneg_right hc (by split_ifs <;> positivity))

private theorem prescribed_nonreal (h : S.DensityInputs J δ) :
    ∃ ℓ r, (S.prescribed S.U S.v δ ℓ r).im ≠ 0 := by
  let r : ZMod (S.n 0) := 0
  have he := (Complex.abs_im_le_norm _).trans (h.perturb_le 0 r)
  have hn : 1 < (S.n 0:ℝ) := by rw [S.n_zero]; linarith [S.real_large]
  have hu := (div_lt_one (zero_lt_one.trans hn)).mpr hn
  refine ⟨0,r,?_⟩
  simp only [Scale.prescribed,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  linarith [(abs_le.mp he).2,h.v_lower 0]

/-- Construct every field of the band input on a fixed grid. Only
the quantitative integer error and line estimates concern the law. -/
def concreteBandInput (S : Scale) (s : S.Signs) (hs : S.Balanced s)
    (j : ℕ) (δ : Seq → S.Shift)
    (hc : ∀ ℓ r, Continuous (fun u => δ u ℓ r))
    (hd : ∀ u ∈ admissible partition (1/(S.N:ℝ)^20), S.DensityInputs (order j) (δ u))
    (he : ∀ u ∈ admissible partition (1/(S.N:ℝ)^20),
      BandBound partition (3*(1/(S.N:ℝ)^20)/4)
        (normalized (order j) S.U (envelope S.W S.v) (S.eta s (order j) (δ u)) - u))
    (hl : ∀ u ∈ admissible partition (1/(S.N:ℝ)^20),
      LineBounds (order j) S.U (envelope S.W S.v) (S.eta s (order j) (δ u))) :
    BandInput j where
  tree := S.tree s
  ψ := partition
  C := bandConstant
  R := 1/(S.N:ℝ)^20
  U := S.U
  B := envelope S.W S.v
  h u := S.prescribed S.U S.v (δ u)
  f u := S.layerArray s (order j) (δ u)
  bands := partition_bands
  radius := by have := S.real_pos; positivity
  even := S.envelope_even
  pos := S.envelope_pos
  realizes u hu := (hd u hu).realization hs
  nonreal u hu := prescribed_nonreal (hd u hu)
  continuous m ℓ := (S.layers_continuous s (order_pos j)
    (S.prescribed_continuous S.U S.v hc) ℓ m).continuousOn
  error := he
  line := hl

/-- For the fixed N it is enough that j ≥ N^200. -/
lemma high_order (S : Scale) {j : ℕ} (hj : S.N^200 ≤ j) :
    (S.N:ℝ)^200 ≤ order j := by
  have hh : (S.N:ℝ)^200 ≤ j := by exact_mod_cast hj
  unfold order
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- All quantitative bounds can have separate scale thresholds. Their
maximum fixes a single grid. For each sufficiently large j, the same
trial displacement and law then enter both solvers. -/
theorem band_inputs_of_concrete (Δ : ∀ S : Scale, Seq → S.Shift) (D : ℝ)
    (hD : 0 ≤ D)
    (hc : ∀ (S : Scale) ℓ r, Continuous (fun u => Δ S u ℓ r))
    (hsmall : ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N →
      ∀ u ∈ admissible partition (1/(S.N:ℝ)^20), Small S D (Δ S u))
    (herror : ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N →
      ∀ {s : S.Signs} {J : ℝ} {u : Seq},
        u ∈ admissible partition (1/(S.N:ℝ)^20) → S.DensityInputs J (Δ S u) →
        S.Balanced s → Small S D (Δ S u) →
        BandBound partition (3*(1/(S.N:ℝ)^20)/4)
          (normalized J S.U (envelope S.W S.v) (S.eta s J (Δ S u)) - u))
    (hline : ∃ N₀ : ℕ, ∀ S : Scale, N₀ ≤ S.N →
      ∀ {s : S.Signs} {J : ℝ} {δ : S.Shift},
        S.DensityInputs J δ → S.Balanced s → Small S D δ →
        LineBounds J S.U (envelope S.W S.v) (S.eta s J δ)) :
    ∀ᶠ j : ℕ in atTop, Nonempty (BandInput j) := by
  obtain ⟨Nd,hNd⟩ := exists_nat_ge D
  obtain ⟨Nr,hr⟩ := Scale.eventually_ready
  obtain ⟨Nv,hv⟩ := Scale.eventually_largeDensity
  obtain ⟨Ns,hsm⟩ := hsmall
  obtain ⟨Ne,he⟩ := herror
  obtain ⟨Nl,hl⟩ := hline
  obtain ⟨S,hS⟩ := SectionFive.arbitrarily_large (Nd + Nr + Nv + Ns + Ne + Nl)
  obtain ⟨s,hs⟩ := S.balanced
  have hN : D ≤ S.N := hNd.trans (Nat.cast_le.mpr (by omega))
  have hsmall' := hsm S (by omega)
  have hready := hr S (by omega)
  have hlarge := hv S (by omega)
  filter_upwards [eventually_ge_atTop (S.N^200)] with j hj
  have hd (u : Seq) (hu : u ∈ admissible partition (1/(S.N:ℝ)^20)) :
      S.DensityInputs (order j) (Δ S u) :=
    ⟨hready,hlarge,high_order S hj,admissible_of_small hD hN (hsmall' u hu)⟩
  refine ⟨concreteBandInput S s hs j (Δ S) (hc S) hd ?_ ?_⟩
  · intro u hu
    exact he S (by omega) hu (hd u hu) hs (hsmall' u hu)
  · intro u hu
    exact hl S (by omega) (hd u hu) hs (hsmall' u hu)

end AbsoluteMoment.Atomic
