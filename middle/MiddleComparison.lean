/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith

namespace ButheMiddle

open Real

/-- A stronger square-root estimate supplies the saving used in the
counting proof once x is at least 5000. -/
theorem saving_of_four_fifths {x : ℝ} (hx : 5000 ≤ x)
    (h : |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * sqrt x) :
    |Chebyshev.psi x - x| ≤ sqrt x * log x * (log x - 2) / (8 * π) := by
  have hxpos : 0 < x := by linarith
  have he : exp (8 : ℝ) ≤ 5000 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ (11 / 4 : ℝ) by linarith [exp_one_lt_d9]) 8).trans (by norm_num)
  have hy : 8 ≤ log x := (le_log_iff_exp_le hxpos).mpr (he.trans hx)
  have hp : 8 * π ≤ log x * (log x - 2) := by
    have hprod := mul_le_mul hy (show (6 : ℝ) ≤ log x - 2 by linarith)
      (by norm_num) (by linarith)
    linarith [pi_lt_d2]
  have hs := sqrt_nonneg x
  calc
    _ ≤ (4 / 5 : ℝ) * sqrt x := h
    _ ≤ sqrt x := by linarith
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      have hprod := mul_le_mul_of_nonneg_left hp hs
      nlinarith only [hprod]

#print axioms saving_of_four_fifths

end ButheMiddle
