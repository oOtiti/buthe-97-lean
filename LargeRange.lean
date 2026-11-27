/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import AnalyticTransfer
import Mathlib.Analysis.Real.Pi.Bounds
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions

/-!
# A larger-range correction from independent published inputs

Büthe 2018 supplies the anchor at 10^19 and the bound up to that point.
Beyond it, the weaker psi bound in Büthe 2016 suffices: Abel summation
costs at most 2 / log x in the relative factor. These input claims are
explicit hypotheses, and the original disputed equation (7.1) is unused.
-/

namespace ButheTail

open Real
open scoped Nat

private abbrev anchor : ℝ := 10 ^ (19 : ℕ)
private noncomputable abbrev K : ℝ := 1 / (8 * Real.pi)

/-- The error band in the printed formula (7.1). -/
noncomputable def printedBand (x : ℝ) : ℝ := sqrt x * log x / (8 * Real.pi)

private lemma K_pos : 0 < K := by
  unfold K
  positivity

private lemma log_ge_of_three_pow_le {x : ℝ} {n : ℕ} (hx : (3 : ℝ) ^ n ≤ x) :
    (n : ℝ) ≤ log x := by
  have he : exp (n : ℝ) ≤ (3 : ℝ) ^ n := by
    rw [← mul_one (n : ℝ), exp_nat_mul]
    gcongr
    linarith [exp_one_lt_d9]
  exact (le_log_iff_exp_le ((exp_pos _).trans_le (he.trans hx))).mpr (he.trans hx)

private lemma log_ge_six {x : ℝ} (hx : 1000 ≤ x) : 6 ≤ log x :=
  log_ge_of_three_pow_le (n := 6) ((by norm_num : (3 : ℝ)^6 ≤ 1000).trans hx)

private lemma log_anchor_ge_forty : 40 ≤ log anchor := by
  have he : exp (40 : ℝ) ≤ (11 / 4 : ℝ)^40 := by
    rw [show (40 : ℝ) = (40 : ℕ) * 1 by norm_num, exp_nat_mul]
    gcongr
    linarith [exp_one_lt_d9]
  apply (le_log_iff_exp_le (by positivity)).mpr
  exact he.trans (by norm_num [anchor])

/-- The original coefficient works on [5000, 10^19] from Büthe 2018 (1.8). -/
theorem printed_band_through_anchor (hcount : Buthe.v1.theorem_2_li_minus_riemann_pi)
    {x : ℝ} (hx : 5000 ≤ x) (hxa : x ≤ 10 ^ (19 : ℕ)) :
    |IEANTN.riemannPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  have hlog := log_ge_six ((by norm_num : (1000 : ℝ) ≤ 5000).trans hx)
  have hlogPos : 0 < log x := by linarith
  have hbound : 8 * Real.pi ≤ log x ^ 2 := by
    have hg : (6 : ℝ) ^ 2 ≤ log x ^ 2 := by gcongr
    linarith [Real.pi_lt_d2]
  rw [abs_sub_comm]
  apply (hcount x (by linarith) hxa).le.trans
  unfold printedBand
  rw [div_le_div_iff₀ hlogPos (by positivity)]
  have h := mul_le_mul_of_nonneg_left hbound (sqrt_nonneg x)
  nlinarith only [h]

private noncomputable def boundaryError (x : ℝ) : ℝ :=
  IEANTN.riemannPrimeCounting x - IEANTN.li x - (Chebyshev.psi x - x) / log x

private lemma psi_2018_relaxed (hpsi : Buthe.v1.theorem_2_psi) {x : ℝ}
    (hx : 1000 ≤ x) (hxa : x ≤ anchor) : |Chebyshev.psi x - x| ≤ sqrt x := by
  rw [abs_sub_comm]
  exact (hpsi x (by linarith) hxa).trans (by linarith [sqrt_nonneg x])

private lemma psi_endpoint_2018 (hpsi : Buthe.v1.theorem_2_psi) {x : ℝ}
    (hx : 1000 ≤ x) (hxa : x ≤ anchor) :
    |(Chebyshev.psi x - x) / log x| ≤ sqrt x / 6 := by
  have hl := log_ge_six hx
  have hp : 0 < log x := by linarith
  rw [abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (psi_2018_relaxed hpsi hx hxa) hp.le).trans
    (div_le_div_of_nonneg_left (sqrt_nonneg x) (by norm_num) hl)

private lemma small_anchor_error (hpsi : Buthe.v1.theorem_2_psi) :
    |boundaryError 1000| ≤ 2100 := by
  have hj := count_nonneg_le_self (by norm_num : (2 : ℝ) ≤ 1000)
  have hl := li_nonneg_le_twice_self (by norm_num : (2 : ℝ) ≤ 1000)
  have hs : sqrt 1000 ≤ 100 := (sqrt_le_left (by norm_num)).2 (by norm_num)
  have he := psi_endpoint_2018 hpsi le_rfl (by norm_num [anchor])
  have hcount : |IEANTN.riemannPrimeCounting 1000 - IEANTN.li 1000| ≤ 2000 := by
    rw [abs_le]
    constructor <;> linarith [hj.1, hj.2, hl.1, hl.2]
  unfold boundaryError
  exact (abs_sub _ _).trans (by linarith only [hcount, he, hs])

/-- Propagate the coarse boundary estimate using only the 2018 psi bound. -/
private lemma boundary_2018 (hpsi : Buthe.v1.theorem_2_psi) {x : ℝ}
    (hx : 1000 ≤ x) (hxa : x ≤ anchor) :
    |boundaryError x| ≤ 2100 + sqrt x / 18 := by
  have hmajor (t : ℝ) (ht : t ∈ Set.Icc (1000 : ℝ) x) :
      |Chebyshev.psi t - t| ≤ (1 / 36 : ℝ) * sqrt t * log t ^ 2 := by
    have hl := log_ge_six ht.1
    have hsq : (6 : ℝ) ^ 2 ≤ log t ^ 2 := by gcongr
    have hg := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 / 36 : ℝ) * sqrt t by positivity)
    exact (psi_2018_relaxed hpsi ht.1 (ht.2.trans hxa)).trans (by nlinarith only [hg])
  have hi := psi_error_integral_bound (K := 1 / 36) (by norm_num : (1 : ℝ) < 1000) hx hmajor
  have hId : boundaryError x = boundaryError 1000 +
      ∫ t in (1000 : ℝ)..x, (Chebyshev.psi t - t) / (t * log t ^ 2) := by
    unfold boundaryError
    linarith only [prime_power_error_identity (by norm_num : (2 : ℝ) < 1000) hx]
  rw [hId]
  exact (abs_add_le _ _).trans
    (by linarith only [small_anchor_error hpsi, hi, sqrt_nonneg (1000 : ℝ)])

private lemma anchor_error (hpsi : Buthe.v1.theorem_2_psi) :
    |IEANTN.riemannPrimeCounting anchor - IEANTN.li anchor -
      (Chebyshev.psi anchor - anchor) / log anchor| ≤ 2 * K * sqrt anchor := by
  have hk : (1 / 16 : ℝ) ≤ 2 * K := by
    unfold K
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  have hs : (10 ^ (9 : ℕ) : ℝ) ≤ sqrt anchor := le_sqrt_of_sq_le (by norm_num [anchor])
  change |boundaryError anchor| ≤ _
  calc
    _ ≤ 2100 + sqrt anchor / 18 := boundary_2018 hpsi (by norm_num [anchor]) le_rfl
    _ ≤ (1 / 16) * sqrt anchor := by norm_num at hs; linarith only [hs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (sqrt_nonneg anchor)

/-- Up to the large anchor, the 2018 psi estimate alone suffices from 10^8. -/
theorem printed_band_through_anchor_from_psi (hpsi : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : 10 ^ (8 : ℕ) ≤ x) (hxa : x ≤ 10 ^ (19 : ℕ)) :
    |IEANTN.riemannPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  have hx1000 : (1000 : ℝ) ≤ x := (by norm_num : (1000 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hx
  have hs : (10 ^ (4 : ℕ) : ℝ) ≤ sqrt x := le_sqrt_of_sq_le (by norm_num at hx ⊢; exact hx)
  have hb := boundary_2018 hpsi hx1000 hxa
  have he := psi_endpoint_2018 hpsi hx1000 hxa
  have hlog : (16 : ℝ) ≤ log x :=
    log_ge_of_three_pow_le (n := 16) ((by norm_num : (3 : ℝ)^16 ≤ 10 ^ (8 : ℕ)).trans hx)
  have hhalf : sqrt x / 2 ≤ printedBand x := by
    unfold printedBand
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h := mul_le_mul_of_nonneg_left
      (show 8 * Real.pi ≤ 2 * log x by linarith [Real.pi_lt_d2]) (sqrt_nonneg x)
    nlinarith only [h]
  have hsplit : IEANTN.riemannPrimeCounting x - IEANTN.li x =
      boundaryError x + (Chebyshev.psi x - x) / log x := by unfold boundaryError; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (le_trans ?_ hhalf)
  norm_num at hs
  linarith only [hb, he, hs]

private lemma hasDerivAt_x_div_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ ↦ x / log x) ((log t - 1) / log t ^ 2) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : log t ≠ 0 := (log_pos ht).ne'
  refine ((hasDerivAt_id t).div (hasDerivAt_log ht0) hlog).congr_deriv ?_
  simp only [id_eq]
  field_simp

private lemma x_div_log_mono : MonotoneOn (fun x : ℝ ↦ x / log x) (Set.Ici (exp 1)) := by
  have hOne : (1 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro t ht
    exact (hasDerivAt_x_div_log (hOne.trans_le ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have hlt : exp (1 : ℝ) < t := ht
    rw [(hasDerivAt_x_div_log (hOne.trans hlt)).deriv]
    have hlog := log_lt_log (exp_pos (1 : ℝ)) hlt
    rw [log_exp] at hlog
    exact div_pos (sub_pos.mpr hlog) (by positivity)

lemma withinRange_of_le {T t x : ℝ} (ht : exp 1 ≤ t) (htx : t ≤ x)
    (hx : Buthe2016.v1.withinRange T x) : Buthe2016.v1.withinRange T t := by
  have hratio := x_div_log_mono ht (ht.trans htx) htx
  exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hratio) (by norm_num)).trans hx

/-- From Büthe 2018 (1.5), (1.8) and Büthe 2016's psi estimate, a factor of
21/20 suffices at every eligible real x ≥ 5000. -/
theorem bound_for_eligible_large_x (hpsi2018 : Buthe.v1.theorem_2_psi)
    (hcount2018 : Buthe.v1.theorem_2_li_minus_riemann_pi)
    (hpsi2016 : Buthe2016.v1.theorem_2_psi) {T x : ℝ}
    (hRh : IEANTN.RiemannHypothesisUpTo T) (hx : 5000 ≤ x)
    (hRange : Buthe2016.v1.withinRange T x) :
    |IEANTN.riemannPrimeCounting x - IEANTN.li x| ≤ (21 / 20 : ℝ) * printedBand x := by
  by_cases hxa : x ≤ anchor
  · have hB : 0 ≤ printedBand x := by
      unfold printedBand
      have hl : 0 ≤ log x := by linarith [log_ge_six (by linarith : 1000 ≤ x)]
      positivity
    exact (printed_band_through_anchor hcount2018 hx hxa).trans
      (le_mul_of_one_le_left hB (by norm_num))
  · have hax : anchor ≤ x := le_of_not_ge hxa
    have hAt : (2 : ℝ) < anchor := by norm_num [anchor]
    have hExp : exp 1 ≤ anchor :=
      exp_one_lt_d9.le.trans (by norm_num [anchor])
    have hlog : 40 ≤ log x :=
      log_anchor_ge_forty.trans (log_le_log (by positivity) hax)
    have hpsi (t : ℝ) (ht : t ∈ Set.Icc anchor x) :
        |Chebyshev.psi t - t| ≤ K * sqrt t * log t ^ 2 := by
      have h59 : 59 < t := (by norm_num [anchor] : (59 : ℝ) < anchor).trans_le ht.1
      have h := hpsi2016 T hRh t h59 (withinRange_of_le (hExp.trans ht.1) ht.2 hRange)
      convert h using 1
      unfold K
      ring
    have h := prime_power_error_bound hAt hax K_pos.le hpsi
    have ha := anchor_error hpsi2018
    have hrel : 2 ≤ log x / 20 := by linarith
    have hprod := mul_le_mul_of_nonneg_left hrel (mul_nonneg K_pos.le (sqrt_nonneg x))
    calc
      _ ≤ K * sqrt x * log x + 2 * K * sqrt x := by
        have hsplit : 2 * K * (sqrt x - sqrt anchor) =
            2 * K * sqrt x - 2 * K * sqrt anchor := by ring
        linarith only [h, ha, hsplit]
      _ ≤ K * sqrt x * log x + (K * sqrt x) * (log x / 20) := by
        rw [show 2 * K * sqrt x = (K * sqrt x) * 2 by ring]
        exact add_le_add le_rfl hprod
      _ = _ := by unfold printedBand K; ring

/-- The paper's Chebyshev function gives a prime power at the endpoint half weight. -/
noncomputable def midpointPsi (t : ℝ) : ℝ :=
  Chebyshev.psi t - (if t = (⌊t⌋₊ : ℝ) then
    ArithmeticFunction.vonMangoldt ⌊t⌋₊ / 2 else 0)

private lemma endpoint_jump_le {t : ℝ} (ht : 1 < t) :
    |Chebyshev.psi t - t| ≤ |midpointPsi t - t| + log t / 2 := by
  let jump := if t = (⌊t⌋₊ : ℝ) then ArithmeticFunction.vonMangoldt ⌊t⌋₊ / 2 else 0
  have hjump : |jump| ≤ log t / 2 := by
    have hl : 0 ≤ log t := log_nonneg ht.le
    by_cases h : t = (⌊t⌋₊ : ℝ)
    · dsimp only [jump]
      rw [ite_eq_left h, abs_of_nonneg (by positivity)]
      have hb := ArithmeticFunction.vonMangoldt_le_log (n := ⌊t⌋₊)
      rw [← h] at hb
      linarith
    · simp only [jump, ite_eq_right h, abs_zero]
      positivity
  have hid : Chebyshev.psi t - t = (midpointPsi t - t) + jump := by
    unfold midpointPsi jump
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hjump)

private lemma enough_to_absorb_jump {t : ℝ} (ht : 256 ≤ t) : (1 / 2 : ℝ) ≤ K * sqrt t := by
  have hs : 16 ≤ sqrt t := le_sqrt_of_sq_le (by norm_num; exact ht)
  have hk : (1 / 32 : ℝ) ≤ K := by
    unfold K
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  calc
    (1 / 2 : ℝ) = (1 / 32) * 16 := by norm_num
    _ ≤ _ := mul_le_mul hk hs (by norm_num) K_pos.le

/-- The half-weight correction spends at most one unit of the
coefficient of the logarithmic saving in Büthe's bound. -/
theorem psi_saving_of_midpoint {t : ℝ} (ht : 256 ≤ t)
    (hmid : |midpointPsi t - t| ≤ sqrt t * log t * (log t - 3) / (8 * π)) :
    |Chebyshev.psi t - t| ≤ printedBand t * (log t - 2) := by
  have ht1 : 1 < t := by linarith
  have hj := mul_le_mul_of_nonneg_right (enough_to_absorb_jump ht) (log_nonneg ht1.le)
  calc
    _ ≤ |midpointPsi t - t| + log t / 2 := endpoint_jump_le ht1
    _ ≤ sqrt t * log t * (log t - 3) / (8 * π) + (K * sqrt t) * log t :=
      add_le_add hmid (by linarith only [hj])
    _ = _ := by unfold printedBand K; ring

/-- Büthe 2016 (7.3) restricted to the analytic tail of its proof. -/
def MidpointPsi73 : Prop :=
  ∀ T t : ℝ, IEANTN.RiemannHypothesisUpTo T → 10 ^ (19 : ℕ) ≤ t →
    Buthe2016.v1.withinRange T t →
      |midpointPsi t - t| ≤ sqrt t * log t * (log t - 3) / (8 * Real.pi)

private theorem printed_band_above_anchor (hpsi2018 : Buthe.v1.theorem_2_psi)
    (hpsi73 : MidpointPsi73) {T x : ℝ} (hRh : IEANTN.RiemannHypothesisUpTo T)
    (hax : anchor ≤ x)
    (hRange : Buthe2016.v1.withinRange T x) :
    |IEANTN.riemannPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  have hAt : (2 : ℝ) < anchor := by norm_num [anchor]
  have hExp : exp 1 ≤ anchor :=
    exp_one_lt_d9.le.trans (by norm_num [anchor])
  have hpsi (t : ℝ) (ht : t ∈ Set.Icc anchor x) :
      |Chebyshev.psi t - t| ≤ K * sqrt t * log t * (log t - 2) := by
    have hp := hpsi73 T t hRh ht.1 (withinRange_of_le (hExp.trans ht.1) ht.2 hRange)
    have h := psi_saving_of_midpoint ((by norm_num [anchor] : (256 : ℝ) ≤ anchor).trans ht.1) hp
    convert h using 1
    unfold printedBand K
    ring
  have h := prime_power_error_bound_with_saving (d := 2) hAt hax K_pos.le
    (by norm_num) hpsi
  have ha := anchor_error hpsi2018
  have hcancel : K * sqrt x * (log x - 2) + 2 * K * (sqrt x - sqrt anchor) =
      printedBand x - 2 * K * sqrt anchor := by unfold printedBand K; ring
  linarith only [h, ha, hcancel]

/-- The printed band on the large range, with only psi estimates as inputs. -/
theorem printed_band_from_psi_bounds (hpsi2018 : Buthe.v1.theorem_2_psi)
    (hpsi73 : MidpointPsi73) {T x : ℝ} (hRh : IEANTN.RiemannHypothesisUpTo T)
    (hx : 10 ^ (8 : ℕ) ≤ x) (hRange : Buthe2016.v1.withinRange T x) :
    |IEANTN.riemannPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  by_cases hxa : x ≤ anchor
  · exact printed_band_through_anchor_from_psi hpsi2018 hx hxa
  · exact printed_band_above_anchor hpsi2018 hpsi73 hRh (le_of_not_ge hxa) hRange

/-- The 2018 counting estimate lowers the threshold to 5000 when supplied. -/
theorem printed_band_for_eligible_large_x (hpsi2018 : Buthe.v1.theorem_2_psi)
    (hcount2018 : Buthe.v1.theorem_2_li_minus_riemann_pi) (hpsi73 : MidpointPsi73)
    {T x : ℝ} (hRh : IEANTN.RiemannHypothesisUpTo T) (hx : 5000 ≤ x)
    (hRange : Buthe2016.v1.withinRange T x) :
    |IEANTN.riemannPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  by_cases hxa : x ≤ anchor
  · exact printed_band_through_anchor hcount2018 hx hxa
  · exact printed_band_above_anchor hpsi2018 hpsi73 hRh (le_of_not_ge hxa) hRange

/-- The large-argument result with the half-weight endpoint convention of (7.1). -/
theorem printed_midpoint_band_for_eligible_large_x (hpsi2018 : Buthe.v1.theorem_2_psi)
    (hcount2018 : Buthe.v1.theorem_2_li_minus_riemann_pi) (hpsi73 : MidpointPsi73)
    {T x : ℝ} (hRh : IEANTN.RiemannHypothesisUpTo T) (hx : 5000 < x)
    (hRange : Buthe2016.v1.withinRange T x) :
    |midpointPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  refine midpoint_error_le_of_full (a := 5000) (by norm_num) hx ?_ ?_
  · unfold printedBand
    have h0 : x ≠ 0 := by linarith
    fun_prop
  · intro t ht
    have he : exp 1 ≤ t :=
      (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 5000)).trans ht.1
    exact printed_band_for_eligible_large_x hpsi2018 hcount2018 hpsi73 hRh ht.1
      (withinRange_of_le he ht.2 hRange)

/-- The paper's midpoint convention with only psi estimates as inputs. -/
theorem printed_midpoint_band_from_psi_bounds (hpsi2018 : Buthe.v1.theorem_2_psi)
    (hpsi73 : MidpointPsi73) {T x : ℝ} (hRh : IEANTN.RiemannHypothesisUpTo T)
    (hx : 10 ^ (8 : ℕ) < x) (hRange : Buthe2016.v1.withinRange T x) :
    |midpointPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  refine midpoint_error_le_of_full (a := 10 ^ (8 : ℕ)) (by norm_num) hx ?_ ?_
  · unfold printedBand
    have h0 : x ≠ 0 := by norm_num at hx; linarith
    fun_prop
  · intro t ht
    have he : exp 1 ≤ t :=
      (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 10 ^ (8 : ℕ))).trans ht.1
    exact printed_band_from_psi_bounds hpsi2018 hpsi73 hRh ht.1
      (withinRange_of_le he ht.2 hRange)

#print axioms riemannPrimeCounting_eq_vonMangoldt_sum
#print axioms prime_power_error_identity
#print axioms prime_power_error_bound
#print axioms printed_band_through_anchor
#print axioms bound_for_eligible_large_x
#print axioms printed_band_for_eligible_large_x
#print axioms printed_midpoint_band_for_eligible_large_x
#print axioms printed_band_through_anchor_from_psi
#print axioms printed_band_from_psi_bounds
#print axioms printed_midpoint_band_from_psi_bounds

end ButheTail
