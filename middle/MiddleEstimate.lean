/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import MiddleComparison
import RSBounds.PsiFinite.Final

namespace ButheMiddle

open Real

/-- The missing estimate for Büthe (7.1), using the kernel-checked
Ramaré bound in RSBounds.PsiFinite.Final. -/
theorem psi_saving_middle {x : ℝ} (hlo : 5000 ≤ x) (hhi : x ≤ (10 : ℝ) ^ 10) :
    |Chebyshev.psi x - x| ≤ sqrt x * log x * (log x - 2) / (8 * π) :=
  saving_of_four_fifths hlo
    (PsiFinite.psi_abs_sub_le_four_fifths_sqrt ((by norm_num : (1500 : ℝ) ≤ 5000).trans hlo) hhi)

#print axioms psi_saving_middle

end ButheMiddle
