import CentralTransform
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Uniform positive lower bound

The cusp has a fixed positive right derivative of order α.
Each half-line contributes the same positive tail after the outer minus
sign. A sufficiently small κ absorbs the bounded-frequency loss into
the Gaussian. The discarded Gaussian tail is o(κ) at the chosen scale.
-/

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate ContDiff
noncomputable section

namespace AbsoluteMoment.Atomic.Central

open Construction ReturnBridge


variable {j N : ℕ} {A E L t κ T : ℝ}

private lemma lower_pair {u : ℝ → ℝ} (y : ℝ)
    (h : ∀ y, (half u y).re + L/2 / rad y ^ m j ≤ A * gauss y) :
    (half u y + half u (-y)).re ≤ 2*A*gauss y - L / rad y ^ m j := by
  have hh := h (-y)
  rw [gauss_neg,rad_neg] at hh
  rw [Complex.add_re]
  linear_combination hh + h y

private lemma positive_combine {G M K B Z X Y : ℝ}
    (ht : 0 < t) (hκ : 0 < κ)
    (hG : 0 ≤ G) (hM : 0 < M)
    (hA : κ*t*(2*B) ≤ K/2) (hZ : Z ≤ κ*(t*L/2))
    (hX : -Z/M ≤ X) (hY : Y ≤ 2*B*G - L/M) :
    min (K/2) (t*L/2) * (G + κ/M) ≤ K*G + X - κ*t*Y := by
  calc
    _ ≤ K/2 * G + t*L/2 * (κ/M) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hG)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    _ ≤ (K - κ*t*(2*B))*G + (κ*(t*L) - Z)/M := by
      refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) hG) ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hM.le
    _ = K*G + (-Z/M) - κ*t*(2*B*G - L/M) := by ring
    _ ≤ _ := sub_le_sub (add_le_add le_rfl hX) (mul_le_mul_of_nonneg_left hY (by positivity))

/-- Uniform lower bound after normalization. The two thresholds control
the magnitude of κ and the size of the Gaussian cutoff error relative
to κ. The smooth factor varies freely within the stated bounds. -/
theorem inverse_lower (hj : m j < N) (hE : 0 < E) (hL : 0 < L) (ht : 0 < t) :
    ∃ c d e : ℝ, 0 < c ∧ 0 < d ∧ 0 < e ∧ ∀ κ T : ℝ,
      0 < κ → 2 ≤ T → κ ≤ d → Real.exp (-T/8) ≤ e*κ →
      ∀ U F : ℝ → ℝ, Regular N E U → U 0 = L →
      (∀ x, F x = terms 0 (stretch cutoff (width T)) x -
        κ*t*terms (alpha j) U |x|) → ∀ y : ℝ,
      c * (gauss y + κ / rad y ^ m j) ≤ (inverseRow (fun x => (F x:ℂ)) y).re := by
  obtain ⟨A,hA,ha⟩ := terms_controlled N (alpha j)
  obtain ⟨D,hD,hd⟩ := cutoffError_controlled (m j)
  obtain ⟨P,hP,hp⟩ := terms_controlled 0 0
  obtain ⟨Q,hQ,hq⟩ := cutoff_uniform 0
  let K := √(2*π)
  let S := ((alpha j).factorial:ℝ)*L
  have hK : 0 < K := by unfold K; positivity
  have hS : 0 < S := by unfold S; positivity
  obtain ⟨B,hB,hb⟩ := lower_half (mul_pos hE hA) hS j
  let c := normalize * min (K/2) (t*S/2)
  let d := (K/2)/(t*(2*B))
  let e := (t*S/2)/(D*cost (m j))
  have hnrm := normalize_pos
  have hcost := cost_pos (m j)
  refine ⟨c,d,e,by unfold c; positivity,by unfold d; positivity,by unfold e; positivity,?_⟩
  intro κ T hκ hT hκ' he U F hU hU0 hf y
  have hw : 1 ≤ width T := by
    have ht' : 0 < T := by linarith
    nlinarith [width_pos ht',width_sq ht']
  have hu := ha E U hU
  have hcut := hp Q _ (hq _ hw).toRegular
  have htail := hd T hT
  have halpha : alpha j ≤ N := by unfold m at hj; unfold alpha; omega
  have hh := hb N _ hu hj (fun _ hi => terms_vanish hU.smooth (hi.le.trans halpha) hi)
    (by rw [terms_boundary hU.smooth halpha,hU0])
  have hw' := whole_split (f := F) (a := κ*t) y (hcut.osc y) (hu.osc y) (hu.osc (-y))
    (fun x hx => by rw [hf,abs_of_nonneg hx])
    (fun x hx => by rw [hf,abs_neg,abs_of_nonneg hx])
  rw [inverse_re,hw',whole_gauss_add y (htail.osc y),Complex.sub_re,Complex.add_re,
    Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  unfold c
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hnrm.le
  refine positive_combine ht hκ (gauss_pos y).le (pow_pos (rad_pos y) _)
    ?_ (Z := Real.exp (-T/8)*D * cost (m j)) ?_ ?_ (lower_pair y hh)
  · rw [mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < t*(2*B))).mp hκ'
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_right he (mul_pos hD hcost).le).trans_eq ?_
    unfold e
    field_simp
  · rw [neg_div]
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (htail.whole_decay le_rfl y))).1

end AbsoluteMoment.Atomic.Central

