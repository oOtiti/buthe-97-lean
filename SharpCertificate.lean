/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import SharpCounting
import SharpNumerics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.IntervalCases

/-!
On a gap between prime powers the count is constant. The two functions
`li - band` and `li + band` increase, so the gap needs just two inequalities.
We check the half-weight value separately at every jump.
-/

open Real Set
namespace ButheSharp

-- Keep the independent certificate reductions from competing for memory.
set_option Elab.async false

theorem band_pos {x : ℝ} (hx : 1 < x) : 0 < band x :=
  div_pos (mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.log_pos hx)) (by positivity)

theorem hasDerivAt_band {x : ℝ} (hx : 0 < x) :
    HasDerivAt band ((Real.log x + 2) / (16 * Real.pi * Real.sqrt x)) x := by
  have h := ((Real.hasDerivAt_sqrt hx.ne').mul
    (Real.hasDerivAt_log hx.ne')).div_const (8 * Real.pi)
  have hs := Real.sq_sqrt hx.le
  have hz : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have hratio : Real.sqrt x * x⁻¹ = 1 / Real.sqrt x := by
    rw [← div_eq_mul_inv, div_eq_div_iff hx.ne' hz]
    simpa [pow_two] using hs
  convert h using 1 <;> first
    | rfl
    | (rw [hratio]; field_simp [Real.pi_ne_zero, hz]; ring)

private theorem envelope_derivatives {x : ℝ} (hx : x ∈ Icc 59 5000) :
    0 < (Real.log x + 2) / (16 * Real.pi * Real.sqrt x) ∧
    2 * ((Real.log x + 2) / (16 * Real.pi * Real.sqrt x)) < 1 / Real.log x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hl : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
  have hlog : Real.log x < 10 :=
    (Real.log_lt_iff_lt_exp hx0).2 (by linarith [hx.2, exp_ten_gt])
  have hs : (7 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith [hx.1])
  have hp : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have hden : (16 * 3 * 7 : ℝ) ≤ 16 * Real.pi * Real.sqrt x := by gcongr
  constructor
  · positivity
  · have hsmall : (Real.log x + 2) / (16 * Real.pi * Real.sqrt x) < 1 / 20 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hlarge := one_div_lt_one_div_of_lt hl hlog
    linarith

/-- The logarithmic integral grows faster than any multiple of the band with slope factor at most 2. -/
theorem shiftedEnvelope_mono {factor : ℝ} (hf : factor ≤ 2) :
    MonotoneOn (fun x ↦ IEANTN.li x - factor * band x) (Icc 59 5000) := by
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x hx ↦ ((hasDerivAt_li (by linarith [hx.1])).sub
      ((hasDerivAt_band (by linarith [hx.1])).const_mul factor)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun y ↦ IEANTN.li y - factor * band y)
        (1 / Real.log x - factor * ((Real.log x + 2) / (16 * Real.pi * Real.sqrt x))) x :=
      (hasDerivAt_li (by linarith [hx.1])).sub
        ((hasDerivAt_band (by linarith [hx.1])).const_mul factor)
    rw [hd.deriv]
    obtain ⟨hpos, hslow⟩ := envelope_derivatives ⟨hx.1.le, hx.2.le⟩
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_right hf hpos.le).trans_lt hslow)

private theorem lowerEnvelope_mono :
    MonotoneOn (fun x ↦ IEANTN.li x - band x) (Icc 59 5000) := by
  simpa using shiftedEnvelope_mono (factor := 1) (by norm_num)

private theorem upperEnvelope_mono :
    MonotoneOn (fun x ↦ IEANTN.li x + band x) (Icc 59 5000) := by
  simpa [sub_neg_eq_add] using shiftedEnvelope_mono (factor := -1) (by norm_num)

/-- No regular gap ends at 59 or 97. At those endpoints check the half-weight
value on the lower side. Everywhere else check the left limit as well. -/
private def lowerCount (n : ℕ) : ℚ :=
  if n = 59 ∨ n = 97 then pointCount n else leftCount n

private def acceptablePoint (n : ℕ) : Bool :=
  numericsOK n && decide (59 ≤ n ∧ n ≤ 5000 ∧
    liHi n - bandLo n ≤ lowerCount n ∧ rightCount n ≤ liLo n + bandLo n)

/-- Each kernel computation checks a short contiguous block of the table. -/
private theorem all_of_blocks {α : Type*} (rows : List α) (check : α → Bool)
    (hsize : rows.length ≤ 16 * 43)
    (hblocks : ∀ i < 43, ((rows.drop (16 * i)).take 16).all check = true) :
    rows.all check = true := by
  apply List.all_eq_true.mpr
  intro row hrow
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
  have hblock : i / 16 < 43 := by omega
  apply List.all_eq_true.mp (hblocks (i / 16) hblock)
  apply List.mem_iff_getElem.mpr
  refine ⟨i % 16, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]
    omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checkedPoints : endpoints.all acceptablePoint = true := by
  refine all_of_blocks endpoints acceptablePoint (by decide +kernel) ?_
  intro i hi
  interval_cases i <;> decide +kernel

private theorem endpoint_bounds {n : ℕ} (hn : n ∈ endpoints) :
    (n : ℝ) ∈ Icc 59 5000 ∧
      IEANTN.li n - band n ≤ (lowerCount n : ℝ) ∧
      (rightCount n : ℝ) ≤ IEANTN.li n + band n := by
  have h := List.all_eq_true.mp checkedPoints n hn
  simp only [acceptablePoint, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hok, h59, h5000, hlow, hhigh⟩ := h
  have hn₂ : (n : ℝ) ∈ Icc 2 5000 := ⟨by exact_mod_cast (show 2 ≤ n by omega),
    by exact_mod_cast h5000⟩
  have hm := numerics_sound (q := (n : ℚ)) hok (by exact_mod_cast hn₂)
  have hlo : (liHi n : ℝ) - (bandLo n : ℝ) ≤ (lowerCount n : ℝ) := by exact_mod_cast hlow
  have hhi : (rightCount n : ℝ) ≤ (liLo n : ℝ) + (bandLo n : ℝ) := by exact_mod_cast hhigh
  push_cast at hm
  exact ⟨⟨by exact_mod_cast h59, hn₂.2⟩, by linarith [hm.2.1, hm.2.2.1],
    by linarith [hm.1, hm.2.2.1]⟩

theorem exceptionalGap : (89, 97) ∈ gaps := by
  decide +kernel

theorem exceptionalCount {x : ℝ} (hx : x ∈ Ioo 89 97) :
    paperCount x = 413 / 15 := by
  have h : rightCount 89 = 413 / 15 := by decide +kernel
  have hgap : paperCount x = (rightCount 89 : ℝ) :=
    paperCount_in_gap (a := 89) (b := 97) exceptionalGap (by decide) (by decide) (by push_cast; exact hx)
  have hreal := congrArg (fun q : ℚ ↦ (q : ℝ)) h
  push_cast at hreal
  exact hgap.trans hreal

theorem bound_outside_exception {x : ℝ} (hx : x ∈ Ioc 59 5000) (he : x ∉ Ioo 89 97) :
    |paperCount x - IEANTN.li x| ≤ band x := by
  rcases locate hx with ⟨n, hn, rfl⟩ | ⟨a, b, hab, hgap⟩
  · obtain ⟨_, hlo, hhi⟩ := endpoint_bounds hn
    have hlpoint : lowerCount n ≤ pointCount n := by
      unfold lowerCount
      split
      · exact le_rfl
      · exact (pointCount_between n).1
    have hlo' : IEANTN.li n - band n ≤ (pointCount n : ℝ) :=
      hlo.trans (by exact_mod_cast hlpoint)
    have hhi' : (pointCount n : ℝ) ≤ IEANTN.li n + band n :=
      (by exact_mod_cast (pointCount_between n).2 :
        (pointCount n : ℝ) ≤ (rightCount n : ℝ)).trans hhi
    rw [paperCount_nat, abs_le]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨ha, hb⟩ := gap_mem_endpoints hab
    obtain ⟨haI, _, hhigh⟩ := endpoint_bounds ha
    obtain ⟨hbI, hlow, _⟩ := endpoint_bounds hb
    have ha59 : 59 ≤ a := by exact_mod_cast haI.1
    have hb5000 : b ≤ 5000 := by exact_mod_cast hbI.2
    have hb59 : b ≠ 59 := by
      intro h
      subst b
      have hlt := hgap.2
      norm_num at hlt
      exact (not_lt_of_ge hx.1.le) hlt
    have hb97 : b ≠ 97 := by
      intro h
      subst b
      have hx89 : x ≤ 89 := le_of_not_gt fun h ↦ he ⟨h, by exact_mod_cast hgap.2⟩
      have h89 : ((89, 0) : ℕ × ℕ) ∈ primePowers := by
        rw [mem_primePowers]
        decide +kernel
      have ha89 : a < 89 := by exact_mod_cast hgap.1.trans_le hx89
      exact gap_has_no_power hab h89 ha59 hb5000 ⟨ha89, by decide⟩
    have hab' : a < b := by exact_mod_cast hgap.1.trans hgap.2
    have hcounts := gap_counts_agree hab ha59 hb5000 hab'
    simp only [lowerCount, hb59, hb97, false_or, ite_false] at hlow
    rw [← hcounts] at hlow
    have hxI : x ∈ Icc 59 5000 := ⟨hx.1.le, hx.2⟩
    have hl := lowerEnvelope_mono hxI hbI hgap.2.le
    have hu := upperEnvelope_mono haI hxI hgap.1.le
    rw [paperCount_in_gap hab ha59 hb5000 hgap, abs_le]
    exact ⟨by linarith [hl.trans hlow], by linarith [hhigh.trans hu]⟩

end ButheSharp
