import MathlibWalkStatement
import PlainStatement

/-!
# Direct check of the public theorem types

All three expected propositions were elaborated using mathlib alone.
The proofs here use no transformations or rewrite steps.
-/

namespace MathlibWalkAudit

theorem check_original : Original :=
  AbsoluteMoment.Atomic.sqrt_n_walk

theorem check_order (d : ℕ) : FiniteOrder d :=
  AbsoluteMoment.Atomic.any_finite_moments d

theorem check_statement : Statement :=
  AbsoluteMoment.Atomic.gaussian_displacement_counterexample

#print axioms check_original
#print axioms check_order
#print axioms check_statement

end MathlibWalkAudit
