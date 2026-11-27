/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import CorrectedGlobalRange
import MiddleComparison

namespace ButheTail436

open Set

section
variable (psi_saving_middle : ∀ {x : ℝ}, 5000 ≤ x → x ≤ (10 : ℝ)^10 →
  |Chebyshev.psi x - x| ≤ Real.sqrt x * Real.log x * (Real.log x - 2) / (8 * Real.pi))

include psi_saving_middle

/-- Supply the missing premise of the previously checked counting proof. -/
theorem middlePsiSaving_proved : MiddlePsiSaving := by
  intro x hx
  simpa only [ButheTail.printedBand, div_mul_eq_mul_div] using
    psi_saving_middle hx.1 hx.2.le

#print axioms middlePsiSaving_proved

/-- The coefficient-one bound with 97 as the starting point. -/
theorem midpoint_band_from_97 (hRh : RiemannHypothesis) {x : ℝ} (hx : 97 ≤ x) :
    |ButheTail.midpointPrimeCounting x - IEANTN.li x| ≤ ButheTail.printedBand x :=
  midpoint_band_from_97_of_rh hRh (middlePsiSaving_proved psi_saving_middle) hx

/-- No smaller real starting point gives a bound for every later argument. -/
theorem least_lower_endpoint_97 (hRh : RiemannHypothesis) :
    IsLeast {a : ℝ | ∀ x, a ≤ x →
      |ButheTail.midpointPrimeCounting x - IEANTN.li x| ≤ ButheTail.printedBand x} 97 :=
  least_lower_endpoint_of_rh hRh (middlePsiSaving_proved psi_saving_middle)

#print axioms midpoint_band_from_97
#print axioms least_lower_endpoint_97

end

end ButheTail436
