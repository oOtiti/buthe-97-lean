/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import PsiSaving
import SharpResult

/-!
# Büthe 2016 (7.1) with the corrected lower endpoint

The counting convention, error band, and restriction on x from the verified
height are the same as in §7. The two Chebyshev estimates are explicit inputs.
-/

open Real Set

namespace ButheTail

/-- The small certificate establishes coefficient one for every real
argument in [97, 5000], including the half-weight count at 97. -/
theorem printed_midpoint_band_small {x : ℝ} (hx : 97 ≤ x) (hupper : x ≤ 5000) :
    |midpointPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  rw [← paperCount_eq_midpointPrimeCounting (by linarith) hupper]
  exact ButheSharp.bound_outside_exception ⟨by linarith, hupper⟩
    (fun h ↦ (not_lt_of_ge hx) h.2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- On the finite range, a smaller lower endpoint admits a counterexample
arbitrarily close to 97. -/
theorem least_lower_endpoint_through_5000 :
    IsLeast {a : ℝ | ∀ x ∈ Icc a 5000,
      |midpointPrimeCounting x - IEANTN.li x| ≤ printedBand x} 97 := by
  refine ⟨fun x hx ↦ printed_midpoint_band_small hx.1 hx.2, ?_⟩
  intro a ha
  by_contra! ha97
  obtain ⟨x, hleft, hright⟩ := exists_between (max_lt ha97 (by norm_num : (96.9 : ℝ) < 97))
  have hnear : (96.9 : ℝ) < x := (le_max_right _ _).trans_lt hleft
  have hupper : x ≤ 5000 := by linarith
  have hgap : x ∈ Ioo (89 : ℝ) 97 := ⟨by linarith, hright⟩
  have he := ha x ⟨(le_max_left _ _).trans hleft.le, hupper⟩
  rw [← paperCount_eq_midpointPrimeCounting (by linarith) hupper,
    ButheSharp.exceptionalCount hgap, abs_le] at he
  have hcounter := ButheSharp.original_factor_fails_at_96_9
  rw [ButheSharp.exceptionalCount (by norm_num : (96.9 : ℝ) ∈ Ioo 89 97)] at hcounter
  have hnum := ButheSharp.numerics_sound (q := 969 / 10) (by decide +kernel) (by norm_num)
  have hli : ((413 / 15 : ℚ) : ℝ) < (ButheSharp.liLo (969 / 10) : ℝ) :=
    Rat.cast_lt.mpr (by decide +kernel)
  norm_num at hli
  norm_num at hnum
  rw [abs_of_neg (by linarith only [hli, hnum.1])] at hcounter
  have hmono := ButheSharp.shiftedEnvelope_mono (factor := 1) (by norm_num)
    (by norm_num : (96.9 : ℝ) ∈ Icc 59 5000)
    (show x ∈ Icc 59 5000 from ⟨by linarith, hupper⟩) hnear.le
  have hlow := he.1
  change -ButheSharp.band x ≤ (413 / 15 : ℝ) - IEANTN.li x at hlow
  linarith only [hcounter, hmono, hlow]

/-- The paper's coefficient-one inequality from 97 to the limit imposed
by the verified height, given one common estimate for psi. -/
theorem printed_midpoint_band_from_97_of_psi_saving (hpsi : PsiSavingFrom5000)
    {T x : ℝ} (hRh : IEANTN.RiemannHypothesisUpTo T) (hx : 97 ≤ x)
    (hT : Buthe2016.v1.withinRange T x) :
    |midpointPrimeCounting x - IEANTN.li x| ≤ sqrt x * log x / (8 * π) := by
  by_cases hsmall : x ≤ 5000
  · exact printed_midpoint_band_small hx hsmall
  · exact midpoint_band_from_5000_of_psi_saving hpsi hRh (lt_of_not_ge hsmall) hT

/-- Recover the two-source version with the same counting proof. -/
theorem printed_midpoint_band_from_97 (hpsi : Buthe.v1.theorem_2_psi)
    (htail : MidpointPsi73) {T x : ℝ}
    (hRh : IEANTN.RiemannHypothesisUpTo T) (hx : 97 ≤ x)
    (hT : Buthe2016.v1.withinRange T x) :
    |midpointPrimeCounting x - IEANTN.li x| ≤ sqrt x * log x / (8 * π) :=
  printed_midpoint_band_from_97_of_psi_saving (psiSavingFrom5000_of_published_estimates hpsi htail)
    hRh hx hT

#print axioms printed_midpoint_band_small
#print axioms least_lower_endpoint_through_5000
#print axioms printed_midpoint_band_from_97

end ButheTail
