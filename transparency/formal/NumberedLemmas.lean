import CircleEvidence
import FinalPower
import IntegerError

/-!
# The eight numbered lemmas

Print the declarations that carry each mathematical assertion. A lemma
in the article can use several declarations. The supplementary checker
also inspects each transitive axiom report, including the reports for
independent_power and lemma8_1 printed by their own source modules.
-/
open AbsoluteMoment.Atomic

-- Lemmas 2.1, 2.2 and 2.3. The constants and thresholds precede the inputs.
#check returns_lemma
#print axioms returns_lemma
#check Central.central_lemma
#print axioms Central.central_lemma
#check Side.side_lemma
#print axioms Side.side_lemma

-- Lemma 4.1. This version allows every sufficiently large real J.
#check BridgeAudit.independent_power
#print BridgeAudit.PowerLaw

-- Lemma 6.1. Bounds for the weighted coefficient, the partial increment
-- and the exact core value, followed by their rescaling to the density.
#check RieszDigits.average_bounds
#print axioms RieszDigits.average_bounds
#check RieszDigits.Blocks.layer_partial
#print axioms RieszDigits.Blocks.layer_partial
#check RieszDigits.Blocks.layer_core
#print axioms RieszDigits.Blocks.layer_core
#check RieszDigits.Blocks.early_localized
#print axioms RieszDigits.Blocks.early_localized

-- Lemma 8.1. The sharper band estimate before the fixed point argument.
#check IntegerError.lemma8_1

-- Lemma 9.1. The linear estimate on each band.
#check SectionNine.Layout.linear_bound
#print axioms SectionNine.Layout.linear_bound

-- Lemma 9.2. Initial value, difference bound and uniform applicability.
#check SectionNine.Layout.origin_bound
#print axioms SectionNine.Layout.origin_bound
#check SectionNine.Layout.higher_bound
#print axioms SectionNine.Layout.higher_bound
#print SectionNine.Layout.factor
#check SectionNine.eventually_concrete
#print axioms SectionNine.eventually_concrete
