import MathlibWalkStatement
import PlainStatement

/-!
# Direct check of the public theorem types

All four expected propositions were elaborated using mathlib alone.
The first four checks verify the types directly. The final proof relates
the compact form of Theorem 1 to the expanded statement in both directions.
-/

namespace MathlibWalkAudit

theorem check_original : Original :=
  AbsoluteMoment.Atomic.corollary1

theorem check_sharpness : Sharpness :=
  AbsoluteMoment.Atomic.corollary2

theorem check_order (d : ℕ) : FiniteOrder d :=
  AbsoluteMoment.Atomic.any_finite_moments d

theorem check_statement : Statement :=
  AbsoluteMoment.Atomic.gaussian_displacement_counterexample

#print axioms check_original
#print axioms check_sharpness
#print axioms check_order
#print axioms check_statement

/- The two implications below keep the same cutoff, scale and measure.
The expanded version also records consequences such as dense atoms and
returns. Its statement was elaborated in MathlibWalkStatement. -/
open AbsoluteMoment.Atomic MeasureTheory ProbabilityTheory

theorem check_theorem1_iff : Theorem1 ↔ Statement := by
  constructor
  · rintro ⟨j₀, hj⟩
    refine ⟨j₀, fun j hj₀ => ?_⟩
    obtain ⟨σ, hσ, μ, h⟩ := hj j hj₀
    refine ⟨σ, μ, hσ, inferInstance, h.concentrated, h.positive_iff hσ,
      h.atom_zero hσ, h.dense_atoms hσ, h.asymmetric, h.not_gaussian hσ,
      h.first_two.1, h.first_two.2, ?_, ?_, h.cutoff, h.real_near_zero,
      fun _ => h.strict_charFun hσ, (h.returns hσ).diverges, (h.returns hσ).limit⟩
    · intro n hn
      exact ⟨sum_integrable_of_positive (by positivity) (h.readings n hn), h.readings n hn⟩
    · intro k hk
      exact ⟨(h.moments k hk).1, gaussian_power_integrable k, (h.moments k hk).2⟩
  · rintro ⟨j₀, hj⟩
    refine ⟨j₀, fun j hj₀ => ?_⟩
    obtain ⟨σ, μ, hσ, hμ, hc, hp, _, _, ha, _, _, _, hr, hm, hcut, hreal, _, _, _⟩ := hj j hj₀
    refine ⟨σ, hσ, ⟨μ, hμ⟩, hc, ?_, ha, fun n hn => (hr n hn).2,
      fun k hk => ⟨(hm k hk).1, (hm k hk).2.2⟩, hcut, hreal⟩
    intro y hy
    have hxy : σ * (y / σ) = y := mul_div_cancel₀ _ (by linarith)
    have hpos := (hp (y / σ)).mpr (by rw [hxy]; exact hy)
    exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hxy))

#print axioms check_theorem1_iff

end MathlibWalkAudit
