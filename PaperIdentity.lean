/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import LargeRange

/-!
# Büthe §7 in the paper's endpoint convention

Both endpoint corrections cancel in the boundary term of Abel summation.
The integral is unchanged because the corrections occur at natural points.
This proves the identity in the paper's convention before any error estimates
are supplied.
-/

open Filter Finset MeasureTheory Real
open scoped Nat

namespace ButheTail

/-- The paper's rule is full weight below the endpoint and half weight at it. -/
noncomputable def halfWeightedSum (weight : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, if x = (n : ℝ) then weight n / 2 else weight n

private lemma halfWeightedSum_eq_sub (weight : ℕ → ℝ) {x : ℝ} (hx : 2 ≤ x) :
    halfWeightedSum weight x = (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, weight n) -
      (if x = (⌊x⌋₊ : ℝ) then weight ⌊x⌋₊ / 2 else 0) := by
  have hpoint (n : ℕ) : x = (n : ℝ) ↔ x = (⌊x⌋₊ : ℝ) ∧ n = ⌊x⌋₊ := by
    constructor
    · intro h
      have hn : ⌊x⌋₊ = n := by rw [h, Nat.floor_natCast]
      exact ⟨by rwa [hn], hn.symm⟩
    · rintro ⟨h, hn⟩
      rwa [hn]
  unfold halfWeightedSum
  calc
    _ = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (weight n - if x = (n : ℝ) then weight n / 2 else 0) := by
      apply sum_congr rfl
      intro n _
      split_ifs <;> ring
    _ = _ := by
      rw [sum_sub_distrib]
      congr 1
      by_cases h : x = (⌊x⌋₊ : ℝ)
      · have hn : 0 < ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 (by linarith)
        rw [ite_eq_left h]
        have he :
            (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, if x = (n : ℝ) then weight n / 2 else 0) =
            ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, if n = ⌊x⌋₊ then weight n / 2 else 0 := by
          apply sum_congr rfl
          intro n _
          have hn' := (hpoint n).trans (and_iff_right h)
          simp only [hn']
        rw [he]
        simp [hn]
      · rw [ite_eq_right h]
        exact sum_eq_zero (fun n _ ↦ ite_eq_right (fun hn ↦ h ((hpoint n).1 hn).1))

theorem midpointPsi_eq_halfWeightedSum {x : ℝ} (hx : 2 ≤ x) :
    midpointPsi x = halfWeightedSum ArithmeticFunction.vonMangoldt x := by
  rw [halfWeightedSum_eq_sub _ hx, midpointPsi, Chebyshev.psi]

theorem midpointPrimeCounting_eq_halfWeightedSum {x : ℝ} (hx : 2 ≤ x) :
    midpointPrimeCounting x =
      halfWeightedSum (fun n ↦ ArithmeticFunction.vonMangoldt n / log (n : ℝ)) x := by
  rw [halfWeightedSum_eq_sub _ hx, midpointPrimeCounting,
    riemannPrimeCounting_eq_vonMangoldt_sum hx]

private lemma midpoint_boundary_eq (t : ℝ) :
    midpointPrimeCounting t - (midpointPsi t - t) / log t =
      IEANTN.riemannPrimeCounting t - (Chebyshev.psi t - t) / log t := by
  by_cases h : t = (⌊t⌋₊ : ℝ)
  · have hl : log (⌊t⌋₊ : ℝ) = log t := congrArg log h.symm
    simp only [midpointPrimeCounting, midpointPsi, ite_eq_left h, hl]
    ring
  · simp [midpointPrimeCounting, midpointPsi, h]

private lemma midpointPsi_ae : midpointPsi =ᵐ[volume] Chebyshev.psi := by
  let naturals : Set ℝ := Set.range (fun n : ℕ ↦ (n : ℝ))
  have hnull : volume naturals = 0 := (Set.countable_range _).measure_zero _
  have hae : ∀ᵐ t : ℝ ∂volume, t ∉ naturals := by
    simpa only [ae_iff, Classical.not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hae] with t ht
  have hn : t ≠ (⌊t⌋₊ : ℝ) := fun h ↦ ht ⟨⌊t⌋₊, h.symm⟩
  simp [midpointPsi, hn]

/-- The Abel identity used in Büthe 2016 §7, with half weights in both counts. -/
theorem midpoint_prime_power_error_identity {a x : ℝ} (ha : 2 < a) (hax : a ≤ x) :
    midpointPrimeCounting x - IEANTN.li x =
      (midpointPrimeCounting a - IEANTN.li a - (midpointPsi a - a) / log a) +
      (midpointPsi x - x) / log x +
      ∫ t in a..x, (midpointPsi t - t) / (t * log t ^ 2) := by
  have hi : (∫ t in a..x, (midpointPsi t - t) / (t * log t ^ 2)) =
      ∫ t in a..x, (Chebyshev.psi t - t) / (t * log t ^ 2) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [midpointPsi_ae] with t ht _
    rw [ht]
  linarith only [prime_power_error_identity ha hax, midpoint_boundary_eq a,
    midpoint_boundary_eq x, hi]

/-- The same identity in the order and signs in which §7 writes it. -/
theorem section7_partial_summation {a x : ℝ} (ha : 2 < a) (hax : a ≤ x) :
    midpointPrimeCounting x - midpointPrimeCounting a =
      IEANTN.li x - IEANTN.li a - (x - midpointPsi x) / log x +
      (a - midpointPsi a) / log a -
        ∫ t in a..x, (t - midpointPsi t) / (t * log t ^ 2) := by
  have hi : (∫ t in a..x, (t - midpointPsi t) / (t * log t ^ 2)) =
      -(∫ t in a..x, (midpointPsi t - t) / (t * log t ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun t _ ↦ by rw [← neg_sub, neg_div])
  have h₁ : (x - midpointPsi x) / log x = -((midpointPsi x - x) / log x) := by
    rw [← neg_sub, neg_div]
  have h₂ : (a - midpointPsi a) / log a = -((midpointPsi a - a) / log a) := by
    rw [← neg_sub, neg_div]
  rw [hi, h₁, h₂]
  linarith only [midpoint_prime_power_error_identity ha hax]

example (T x : ℝ) :
    Buthe2016.v1.withinRange T x ↔ 4.92 * sqrt (x / log x) ≤ T := Iff.rfl

/-- Check the analytical extension against its fully spelled-out signature.
The hypothesis and cutoff differences from the printed theorem remain visible. -/
example
    (h2018 : ∀ x : ℝ, 11 < x → x ≤ 10 ^ (19 : ℕ) →
      |x - Chebyshev.psi x| ≤ 0.94 * sqrt x)
    (h73 : ∀ T t : ℝ, IEANTN.RiemannHypothesisUpTo T → 10 ^ (19 : ℕ) ≤ t →
      4.92 * sqrt (t / log t) ≤ T →
      |midpointPsi t - t| ≤ sqrt t * log t * (log t - 3) / (8 * π))
    (T x : ℝ) (hRh : IEANTN.RiemannHypothesisUpTo T) (hx : 10 ^ (8 : ℕ) < x)
    (hT : 4.92 * sqrt (x / log x) ≤ T) :
    |midpointPrimeCounting x - IEANTN.li x| ≤ sqrt x * log x / (8 * π) :=
  printed_midpoint_band_from_psi_bounds h2018 h73 hRh hx hT

#print axioms midpointPsi_eq_halfWeightedSum
#print axioms midpointPrimeCounting_eq_halfWeightedSum
#print axioms midpoint_prime_power_error_identity
#print axioms section7_partial_summation

end ButheTail
