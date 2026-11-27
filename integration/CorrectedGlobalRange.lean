/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import NearThreshold
import SchoenfeldSaving

open Real Set

namespace ButheTail436

private theorem finite_rh_from_rh (hRh : RiemannHypothesis) (T : ℝ) :
    IEANTN.RiemannHypothesisUpTo T := by
  refine ⟨fun z ↦ ?_⟩
  rcases z with ⟨s, hs, _, hz⟩
  have hne : s ≠ 1 := by
    intro he
    subst s
    exact (lt_irrefl 1) (by simpa using hs.2)
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, he⟩
    have hre := congrArg Complex.re he
    simp at hre
    linarith [hs.1, Nat.cast_nonneg (α := ℝ) n]
  exact (ne_of_gt hs.1) (hRh s hz htriv hne)

/-- Only the middle part of the same Chebyshev estimate is needed. -/
def MiddlePsiSaving : Prop :=
  ∀ t ∈ Ico (5000 : ℝ) (10 ^ (10 : ℕ)),
    |Chebyshev.psi t - t| ≤ ButheTail.printedBand t * (log t - 2)

/-- Splice the actual proof from 10^10 into the original counting argument.
The small interval uses the same half weights and logarithmic integral. -/
theorem midpoint_band_from_97_of_rh (hRh : RiemannHypothesis) (hmid : MiddlePsiSaving)
    {x : ℝ} (hx : 97 ≤ x) :
    |ButheTail.midpointPrimeCounting x - IEANTN.li x| ≤ ButheTail.printedBand x := by
  have hpsi : ButheTail.PsiSavingFrom5000 := by
    intro _ t _ ht _
    by_cases htop : (10 : ℝ)^10 ≤ t
    · exact psi_saving_from_1e10_of_rh hRh htop
    · exact hmid t ⟨ht, lt_of_not_ge htop⟩
  exact ButheTail.printed_midpoint_band_from_97_of_psi_saving hpsi
    (finite_rh_from_rh hRh (4.92 * sqrt (x / log x))) hx le_rfl

/-- Combine the right-hand proof with counterexamples arbitrarily close to 97 from the left. -/
theorem least_lower_endpoint_of_rh (hRh : RiemannHypothesis) (hmid : MiddlePsiSaving) :
    IsLeast {a : ℝ | ∀ x, a ≤ x →
      |ButheTail.midpointPrimeCounting x - IEANTN.li x| ≤ ButheTail.printedBand x} 97 := by
  refine ⟨fun _ hx ↦ midpoint_band_from_97_of_rh hRh hmid hx, ?_⟩
  intro a ha
  apply ButheTail.least_lower_endpoint_through_5000.2
  exact fun x hx ↦ ha x hx.1

/-- On the paper's original domain, the same crossing accounts for every
failure after the high-range estimate has been spliced in. -/
theorem midpoint_band_on_paper_domain_of_rh (hRh : RiemannHypothesis)
    (hmid : MiddlePsiSaving) :
    ∃ c ∈ Ioo (96.28 : ℝ) 96.30,
      IEANTN.li c - ButheTail.printedBand c = 413 / 15 ∧
      ∀ x : ℝ, 59 < x →
        (|ButheTail.midpointPrimeCounting x - IEANTN.li x| ≤ ButheTail.printedBand x ↔
          x ≤ c ∨ 97 ≤ x) := by
  obtain ⟨c, hc, he, hleft⟩ := ButheTail.printed_midpoint_band_exception_interval
  refine ⟨c, hc, he, ?_⟩
  intro x hx
  by_cases hlow : x ≤ 5000
  · exact hleft x ⟨hx, hlow⟩
  · have h97 : 97 ≤ x := by linarith [lt_of_not_ge hlow]
    exact ⟨fun _ ↦ Or.inr h97, fun _ ↦ midpoint_band_from_97_of_rh hRh hmid h97⟩

#print axioms midpoint_band_from_97_of_rh
#print axioms least_lower_endpoint_of_rh
#print axioms midpoint_band_on_paper_domain_of_rh

end ButheTail436
