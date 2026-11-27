/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import IntermediateRange

/-!
# One transfer from 5000

A single bound for psi with a logarithmic saving controls the counting
error everywhere above the same anchor. The two published sources
can be supplied to establish this bound on their respective ranges.
-/

open Real Set

namespace ButheTail

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private lemma lcm_5000_bounds :
    (2 : ℕ)^7210 ≤ Nat.lcmUpto 5000 ∧ Nat.lcmUpto 5000 ≤ (2 : ℕ)^7211 := by
  decide +kernel

/-- Certify psi at the one anchor by bracketing its LCM between powers of 2. -/
private lemma psi_5000_error : |Chebyshev.psi 5000 - 5000| ≤ 3 := by
  have hlo : (2 : ℝ)^7210 ≤ (Nat.lcmUpto 5000 : ℝ) := by exact_mod_cast lcm_5000_bounds.1
  have hhi : (Nat.lcmUpto 5000 : ℝ) ≤ (2 : ℝ)^7211 := by exact_mod_cast lcm_5000_bounds.2
  have hpos : 0 < (Nat.lcmUpto 5000 : ℝ) := (by positivity : 0 < (2 : ℝ)^7210).trans_le hlo
  have hl := log_le_log (by positivity : 0 < (2 : ℝ)^7210) hlo
  have hr := log_le_log hpos hhi
  rw [log_pow] at hl hr
  rw [show (5000 : ℝ) = ((5000 : ℕ) : ℝ) by norm_num, Chebyshev.psi_eq_log_lcmUpto, abs_le]
  norm_num only [Nat.cast_ofNat] at hl hr ⊢
  constructor
  · linarith only [hl, log_two_gt_d9]
  · linarith only [hr, log_two_lt_d9]

private lemma anchor_5000_error :
    |IEANTN.riemannPrimeCounting 5000 - IEANTN.li 5000 -
      (Chebyshev.psi 5000 - 5000) / log 5000| ≤ (2 / (8 * π)) * sqrt 5000 := by
  have hl := log_ge_eight (show (5000 : ℝ) ≤ 5000 from le_rfl)
  have hψ : |(Chebyshev.psi 5000 - 5000) / log 5000| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < log 5000), div_le_iff₀ (by linarith : 0 < log 5000)]
    linarith [psi_5000_error]
  have hs : (70 : ℝ) ≤ sqrt 5000 := le_sqrt_of_sq_le (by norm_num)
  have htarget : (3 : ℝ) ≤ (2 / (8 * π)) * sqrt 5000 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [pi_lt_d2]
  exact (abs_sub _ _).trans ((by linarith [error_at_5000, hψ] : _ ≤ (3 : ℝ)).trans htarget)

/-- A common sufficient input to the transfer across all arguments above
5000. The restriction on the verified height is the one in Büthe's Theorem 2. -/
def PsiSavingFrom5000 : Prop :=
  ∀ T t : ℝ, IEANTN.RiemannHypothesisUpTo T → 5000 ≤ t → Buthe2016.v1.withinRange T t →
    |Chebyshev.psi t - t| ≤ printedBand t * (log t - 2)

theorem psiSavingFrom5000_of_published_estimates (hpsi : Buthe.v1.theorem_2_psi)
    (htail : MidpointPsi73) : PsiSavingFrom5000 := by
  intro T t hRh ht hT
  by_cases hmid : t ≤ (10 : ℝ)^19
  · have hs := sqrt_nonneg t
    have hy := log_ge_eight ht
    have hmain : 8 * π ≤ log t * (log t - 2) := by
      have h := mul_le_mul (show (8 : ℝ) ≤ log t by linarith)
        (show (6 : ℝ) ≤ log t - 2 by linarith) (by norm_num) (by linarith)
      linarith [pi_lt_d2]
    have he := hpsi t (by linarith) hmid
    rw [abs_sub_comm] at he
    refine (he.trans (show (0.94 : ℝ) * sqrt t ≤ sqrt t by linarith only [hs])).trans ?_
    unfold printedBand
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hmain hs
    nlinarith only [hm, hs]
  · exact psi_saving_of_midpoint (by linarith)
      (htail T t hRh (le_of_not_ge hmid) hT)

private theorem full_band_from_5000 (hpsi : PsiSavingFrom5000) {T x : ℝ}
    (hRh : IEANTN.RiemannHypothesisUpTo T) (hx : 5000 ≤ x)
    (hT : Buthe2016.v1.withinRange T x) :
    |IEANTN.riemannPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  let K : ℝ := 1 / (8 * π)
  have henv (t : ℝ) (ht : t ∈ Icc (5000 : ℝ) x) :
      |Chebyshev.psi t - t| ≤ K * sqrt t * log t * (log t - 2) := by
    have hExp : exp 1 ≤ t :=
      (by linarith [exp_one_lt_d9] : exp 1 ≤ 5000).trans ht.1
    have h := hpsi T t hRh ht.1 (withinRange_of_le hExp ht.2 hT)
    convert h using 1
    unfold K printedBand
    ring
  have h := prime_power_error_bound_with_saving (K := K) (d := 2)
    (by norm_num : (2 : ℝ) < 5000) hx (by dsimp [K]; positivity) (by norm_num) henv
  have ha := anchor_5000_error
  calc
    _ ≤ 2 * K * sqrt 5000 + K * sqrt x * (log x - 2) + 2 * K * (sqrt x - sqrt 5000) := by
      have ha' : |IEANTN.riemannPrimeCounting 5000 - IEANTN.li 5000 -
          (Chebyshev.psi 5000 - 5000) / log 5000| ≤ 2 * K * sqrt 5000 := by
        convert ha using 1
        dsimp [K]
        ring
      exact h.trans (add_le_add (add_le_add ha' le_rfl) le_rfl)
    _ = _ := by unfold K printedBand; ring

/-- For every upper endpoint, the integral spends exactly the allowance
provided by the logarithmic saving in the single psi bound. -/
theorem midpoint_band_from_5000_of_psi_saving (hpsi : PsiSavingFrom5000) {T x : ℝ}
    (hRh : IEANTN.RiemannHypothesisUpTo T) (hx : 5000 < x)
    (hT : Buthe2016.v1.withinRange T x) :
    |midpointPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  refine midpoint_error_le_of_full (a := 5000) (by norm_num) hx ?_ ?_
  · unfold printedBand
    have h0 : x ≠ 0 := by linarith
    fun_prop
  · intro t ht
    have hExp : exp 1 ≤ t := (by linarith [exp_one_lt_d9] : exp 1 ≤ 5000).trans ht.1
    exact full_band_from_5000 hpsi hRh ht.1 (withinRange_of_le hExp ht.2 hT)

#print axioms psiSavingFrom5000_of_published_estimates
#print axioms midpoint_band_from_5000_of_psi_saving

end ButheTail
