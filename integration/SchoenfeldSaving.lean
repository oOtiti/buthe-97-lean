/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import Schoenfeld.PsiSharp
import RSBounds.Rosser1941

open Real

namespace ButheTail436

/-- On the entire range of the explicit zero-sum estimate, its negative term
already supplies the saving needed by the Abel-summation proof for psi. -/
theorem psi_saving_from_1e10_of_rh (hRh : RiemannHypothesis) {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) :
    |Chebyshev.psi x - x| ≤ sqrt x * log x / (8 * π) * (log x - 2) := by
  have hRosser : Schoenfeld.RosserZeroCount := fun T hT ↦
    TernaryGoldbach.RSBounds.Rosser1941.zero_count_bounds T hT
  have h := Schoenfeld.psi_explicit hRh hRosser hx
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < (10 : ℝ)^10).trans_le hx
  have hexp : exp (22 : ℝ) ≤ (10 : ℝ)^10 := by
    rw [show (22 : ℝ) = (22 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le
      (by linarith [exp_one_lt_d9] : exp 1 ≤ (11 / 4 : ℝ)) 22).trans (by norm_num)
  have hy : 22 ≤ log x := (le_log_iff_exp_le hx0).mpr (hexp.trans hx)
  have hy0 : 0 ≤ log x := by linarith
  have hπ : 2 / (8 * π) ≤ (1 / 12 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pi_gt_d2]
  have hlinear : 2 / (8 * π) * log x ≤ 0.2985 * log x - 4.62 := by
    have hm := mul_le_mul_of_nonneg_right hπ hy0
    linarith
  calc
    _ ≤ sqrt x * (log x ^ 2 / (8 * π) - 0.2985 * log x + 4.62) := h
    _ ≤ sqrt x * (log x ^ 2 / (8 * π) - 2 / (8 * π) * log x) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlinear]) (sqrt_nonneg _)
    _ = _ := by ring

#print axioms psi_saving_from_1e10_of_rh

end ButheTail436
