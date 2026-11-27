/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import PaperIdentity
import SharpCounting
import SharpNumerics

/-!
# Büthe's counting bound from 5000 to 10^19

Identify the finite count with the global definition, then propagate the
error at the single anchor 5000. Büthe 2018 (1.5) is an explicit input.
-/

open Finset Real Set
open scoped Nat

namespace ButheTail

/-- The finite count and the global half-weight count coincide on the certificate's domain. -/
theorem paperCount_eq_midpointPrimeCounting {x : ℝ} (hx : 2 ≤ x) (hx₅ : x ≤ 5000) :
    ButheSharp.paperCount x = midpointPrimeCounting x := by
  classical
  have hx0 : 0 ≤ x := by linarith
  have hf : ∀ n : ℕ, n ≤ ⌊x⌋₊ ↔ (n : ℝ) ≤ x :=
    fun _ ↦ Nat.le_floor_iff hx0
  rw [ButheSharp.paperCount_eq_weighted_sum, midpointPrimeCounting_eq_halfWeightedSum hx,
    halfWeightedSum, ← List.sum_toFinset _ ButheSharp.primePowers_nodup]
  let weight (n : ℕ) := ArithmeticFunction.vonMangoldt n / log (n : ℝ)
  let weightPair (p : ℕ × ℕ) : ℝ :=
    if (ButheSharp.powerValue p : ℝ) < x then 1 / ((p.2 + 1 : ℕ) : ℝ)
    else 1 / (2 * ((p.2 + 1 : ℕ) : ℝ))
  have hfiltered :
      (∑ p ∈ ButheSharp.primePowers.toFinset,
        if (ButheSharp.powerValue p : ℝ) < x then 1 / ((p.2 + 1 : ℕ) : ℝ)
        else if (ButheSharp.powerValue p : ℝ) = x then 1 / (2 * ((p.2 + 1 : ℕ) : ℝ)) else 0) =
      ∑ p ∈ ButheSharp.primePowers.toFinset with (ButheSharp.powerValue p : ℝ) ≤ x, weightPair p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    rcases lt_trichotomy (ButheSharp.powerValue p : ℝ) x with h | h | h
    · simp [weightPair, h, h.le]
    · simp [weightPair, h]
    · simp [weightPair, h.ne', not_le_of_gt h, not_lt_of_gt h]
  rw [hfiltered]
  have hsum :
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, if x = (n : ℝ) then weight n / 2 else weight n) =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter IsPrimePow,
        if x = (n : ℝ) then weight n / 2 else weight n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : IsPrimePow n
    · simp [h]
    · simp [h, weight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
  rw [hsum]
  refine Finset.sum_bij (fun p _ ↦ ButheSharp.powerValue p) ?_ ?_ ?_ ?_
  · rintro ⟨p, k⟩ h
    rw [Finset.mem_filter, List.mem_toFinset, ButheSharp.mem_primePowers] at h
    have hp := h.1.1
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨pow_pos hp.pos _, (hf _).mpr h.2⟩, ⟨p, k + 1, hp.prime, by omega, rfl⟩⟩
  · rintro ⟨p, k⟩ hp ⟨q, l⟩ hq hpq
    rw [Finset.mem_filter, List.mem_toFinset, ButheSharp.mem_primePowers] at hp hq
    obtain ⟨rfl, rfl⟩ := hp.1.1.pow_inj hq.1.1 hpq
    rfl
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨p, k, hp, hk, rfl⟩ := hn.2
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hle : (p ^ (j + 1) : ℕ) ≤ 5000 := by
      exact_mod_cast ((hf _).mp hn.1.2).trans hx₅
    exact ⟨(p, j), by
      rw [Finset.mem_filter, List.mem_toFinset, ButheSharp.mem_primePowers]
      exact ⟨⟨Nat.prime_iff.mpr hp, hle⟩, (hf _).mp hn.1.2⟩, rfl⟩
  · rintro ⟨p, k⟩ hp
    rw [Finset.mem_filter, List.mem_toFinset, ButheSharp.mem_primePowers] at hp
    have hw : weight (ButheSharp.powerValue (p, k)) = 1 / ((k + 1 : ℕ) : ℝ) :=
      prime_power_weight hp.1.1 (by omega)
    dsimp only [weightPair]
    rw [hw]
    rcases hp.2.lt_or_eq with h | h
    · rw [ite_eq_left h, ite_eq_right h.ne.symm]
    · rw [ite_eq_right (not_lt_of_ge h.ge), ite_eq_left h.symm]
      ring

/-- The 5000 endpoint is already in the small certificate. -/
lemma error_at_5000 :
    |IEANTN.riemannPrimeCounting 5000 - IEANTN.li 5000| ≤ 2 := by
  have hnum := ButheSharp.numerics_sound (q := 5000) (by decide +kernel) (by norm_num)
  have hlo : ButheSharp.pointCount 5000 - ButheSharp.liLo 5000 ≤ 2 := by decide +kernel
  have hhi : ButheSharp.liHi 5000 - ButheSharp.pointCount 5000 ≤ 2 := by decide +kernel
  have hlow : (ButheSharp.pointCount 5000 : ℝ) - ButheSharp.liLo 5000 ≤ 2 := by exact_mod_cast hlo
  have hhigh : (ButheSharp.liHi 5000 : ℝ) - ButheSharp.pointCount 5000 ≤ 2 := by exact_mod_cast hhi
  have hzero : ArithmeticFunction.vonMangoldt 5000 = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (by decide +kernel)
  have he : midpointPrimeCounting 5000 = IEANTN.riemannPrimeCounting 5000 := by
    simp [midpointPrimeCounting, hzero]
  rw [← he, ← paperCount_eq_midpointPrimeCounting (by norm_num) le_rfl,
    show (5000 : ℝ) = (↑(5000 : ℕ) : ℝ) by norm_num, ButheSharp.paperCount_nat, abs_le]
  norm_num at hnum ⊢
  exact ⟨by linarith only [hnum.2.1, hhigh], by linarith only [hnum.1, hlow]⟩

lemma log_ge_eight {x : ℝ} (hx : 5000 ≤ x) : 8 ≤ log x := by
  have he : exp (8 : ℝ) ≤ (11 / 4 : ℝ)^8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, exp_nat_mul]
    gcongr
    linarith [exp_one_lt_d9]
  exact (le_log_iff_exp_le (by linarith)).mpr (he.trans ((by norm_num : (11 / 4 : ℝ)^8 ≤ 5000).trans hx))

private lemma psi_error_from_2018 (hpsi : Buthe.v1.theorem_2_psi) {t : ℝ}
    (ht : 5000 ≤ t) (hupper : t ≤ 10 ^ (19 : ℕ)) : |Chebyshev.psi t - t| ≤ sqrt t := by
  rw [abs_sub_comm]
  exact (hpsi t (by linarith) hupper).trans (by linarith [sqrt_nonneg t])

private lemma endpoint_from_2018 (hpsi : Buthe.v1.theorem_2_psi) {t : ℝ}
    (ht : 5000 ≤ t) (hupper : t ≤ 10 ^ (19 : ℕ)) :
    |(Chebyshev.psi t - t) / log t| ≤ sqrt t / 8 := by
  have hl := log_ge_eight ht
  rw [abs_div, abs_of_pos (by linarith : 0 < log t)]
  calc
    _ ≤ sqrt t / log t := div_le_div_of_nonneg_right (psi_error_from_2018 hpsi ht hupper) (by linarith)
    _ ≤ sqrt t / 8 := div_le_div_of_nonneg_left (sqrt_nonneg _) (by norm_num) hl

/-- The original coefficient on the middle interval follows from Büthe 2018
(1.5) and a single anchor at 5000. The integrand is bounded by 1/(64 sqrt t). -/
theorem printed_band_middle_from_psi (hpsi : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : 5000 ≤ x) (hupper : x ≤ 10 ^ (19 : ℕ)) :
    |IEANTN.riemannPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  have hmajor (t : ℝ) (ht : t ∈ Icc (5000 : ℝ) x) :
      |Chebyshev.psi t - t| ≤ (1 / 64 : ℝ) * sqrt t * log t ^ 2 := by
    have hlog := log_ge_eight ht.1
    have hsq : (8 : ℝ)^2 ≤ log t ^ 2 := by gcongr
    have h := mul_le_mul_of_nonneg_left hsq (sqrt_nonneg t)
    exact (psi_error_from_2018 hpsi ht.1 (ht.2.trans hupper)).trans (by nlinarith only [h])
  have hi := psi_error_integral_bound (K := 1 / 64) (by norm_num : (1 : ℝ) < 5000) hx hmajor
  have hdecompose := prime_power_error_identity (by norm_num : (2 : ℝ) < 5000) hx
  have hsplit :
      IEANTN.riemannPrimeCounting x - IEANTN.li x =
        ((IEANTN.riemannPrimeCounting 5000 - IEANTN.li 5000) -
          (Chebyshev.psi 5000 - 5000) / log 5000) +
        (∫ t in (5000 : ℝ)..x, (Chebyshev.psi t - t) / (t * log t ^ 2))
        + (Chebyshev.psi x - x) / log x := by linarith only [hdecompose]
  have ha := endpoint_from_2018 hpsi (show (5000 : ℝ) ≤ 5000 from le_rfl) (hx.trans hupper)
  have he := endpoint_from_2018 hpsi hx hupper
  have hs := sqrt_le_sqrt hx
  have h70 : (70 : ℝ) ≤ sqrt x := le_sqrt_of_sq_le (by linarith)
  have hband : (3 / 10 : ℝ) * sqrt x ≤ printedBand x := by
    unfold printedBand
    rw [le_div_iff₀ (by positivity)]
    have hc : (3 / 10 : ℝ) * (8 * π) ≤ log x := by
      linarith [log_ge_eight hx, pi_lt_d2]
    nlinarith only [mul_le_mul_of_nonneg_left hc (sqrt_nonneg x)]
  rw [hsplit]
  calc
    _ ≤ (|IEANTN.riemannPrimeCounting 5000 - IEANTN.li 5000| +
          |(Chebyshev.psi 5000 - 5000) / log 5000|) +
        |∫ t in (5000 : ℝ)..x, (Chebyshev.psi t - t) / (t * log t ^ 2)| +
        |(Chebyshev.psi x - x) / log x| :=
      by
        refine (abs_add_le ..).trans (add_le_add ?_ le_rfl)
        exact (abs_add_le ..).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (3 / 10 : ℝ) * sqrt x := by linarith only [error_at_5000, ha, hi, he, hs, h70]
    _ ≤ printedBand x := hband

theorem printed_midpoint_band_middle_from_psi (hpsi : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : 5000 < x) (hupper : x ≤ 10 ^ (19 : ℕ)) :
    |midpointPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  refine midpoint_error_le_of_full (a := 5000) (by norm_num) hx ?_ ?_
  · unfold printedBand
    have h0 : x ≠ 0 := by linarith
    fun_prop
  · exact fun t ht ↦ printed_band_middle_from_psi hpsi ht.1 (ht.2.trans hupper)

#print axioms paperCount_eq_midpointPrimeCounting
#print axioms printed_midpoint_band_middle_from_psi

end ButheTail
