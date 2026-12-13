import EnvelopeBasic

/-!
# Comparison with the one-sided level weights of Section 7

The manuscript uses a one-sided auxiliary normalization. The actual
probabilities P and the trial equations keep both signs in Lean and in
the manuscript. The auxiliary weights differ by at most a factor of two.
-/
noncomputable section
namespace ManuscriptPeak
open SectionFive SectionSeven

def oneSided (S : Scale) (ξ : ℝ) := ∑' ℓ, branch S.W S.v ℓ true |ξ|
def A (S : Scale) (ℓ : ℕ) (ξ : ℝ) := branch S.W S.v ℓ true |ξ| / oneSided S ξ

theorem compare (S : Scale) (ℓ : ℕ) (ξ : ℝ) :
    A S ℓ ξ / 2 ≤ S.peak ℓ ξ ∧ S.peak ℓ ξ ≤ A S ℓ ξ := by
  have lo (j : ℕ) : branch S.W S.v j true |ξ| ≤ ∑ τ, branch S.W S.v j τ ξ := by
    rw [←S.oriented_branch]
    exact Finset.single_le_sum (f := fun σ => branch S.W S.v j σ ξ)
      (fun σ _ => (S.branch_pos _ _ _).le) (Finset.mem_univ _)
  have hi (j : ℕ) : (∑ τ, branch S.W S.v j τ ξ) ≤ 2 * branch S.W S.v j true |ξ| := by
    have hm (τ : Bool) : branch S.W S.v j τ ξ ≤ branch S.W S.v j true |ξ| :=
      (div_le_div_iff_of_pos_right (S.envelope_pos ξ)).mp (S.fraction_le_peak j τ ξ)
    rw [Fintype.sum_bool,two_mul]
    exact add_le_add (hm _) (hm _)
  have hs := (S.envelope_summable ξ).of_nonneg_of_le
    (fun j => (S.branch_pos j true |ξ|).le) lo
  have hl : oneSided S ξ ≤ envelope S.W S.v ξ :=
    hs.tsum_le_tsum lo (S.envelope_summable ξ)
  have hu : envelope S.W S.v ξ ≤ 2 * oneSided S ξ := by
    rw [oneSided,←tsum_mul_left]
    exact (S.envelope_summable ξ).tsum_le_tsum hi (hs.mul_left _)
  have hp : 0 < oneSided S ξ := by linarith [S.envelope_pos ξ]
  rw [A,Scale.peak,div_div]
  constructor
  · exact div_le_div_of_nonneg_left (S.branch_pos _ _ _).le (S.envelope_pos ξ)
      (by linarith)
  · exact div_le_div_of_nonneg_left (S.branch_pos _ _ _).le hp hl

#print axioms compare
end ManuscriptPeak
