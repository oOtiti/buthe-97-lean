/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import CorrectedRange
import Mathlib.Topology.Order.IntermediateValue

/-!
The lower edge of the error band crosses the constant count on (89, 97)
exactly once. This identifies the whole exceptional interval in the
original small range of (7.1).
-/

namespace ButheTail

open Real Set

private noncomputable def lowerEdge (x : ℝ) : ℝ := IEANTN.li x - ButheSharp.band x

private theorem band_strictMono : StrictMonoOn ButheSharp.band (Icc 59 5000) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x hx ↦ (ButheSharp.hasDerivAt_band (by linarith [hx.1])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h0 : 0 < x := by linarith [hx.1]
    have hlog : 0 < log x := log_pos (by linarith [hx.1])
    rw [(ButheSharp.hasDerivAt_band h0).deriv]
    positivity

private theorem lowerEdge_strictMono : StrictMonoOn lowerEdge (Icc 59 5000) := by
  intro x hx y hy hxy
  have h := ButheSharp.shiftedEnvelope_mono (factor := 2) (by norm_num) hx hy hxy.le
  have hb := band_strictMono hx hy hxy
  dsimp [lowerEdge] at h ⊢
  linarith only [h, hb]

private lemma lowerEdge_9628 : lowerEdge 96.28 < (413 / 15 : ℝ) := by
  have h := ButheSharp.numerics_sound (q := 2407 / 25) (by decide +kernel) (by norm_num)
  have hcert : ButheSharp.liHi (2407 / 25) - ButheSharp.bandLo (2407 / 25) < (413 / 15 : ℚ) :=
    by decide +kernel
  have hcert' : ((ButheSharp.liHi (2407 / 25) - ButheSharp.bandLo (2407 / 25) : ℚ) : ℝ)
      < ((413 / 15 : ℚ) : ℝ) := Rat.cast_lt.mpr hcert
  push_cast at hcert'
  norm_num at h hcert'
  unfold lowerEdge
  linarith only [h.2.1, h.2.2.1, hcert']

private lemma lowerEdge_9630 : (413 / 15 : ℝ) < lowerEdge 96.30 := by
  have h := ButheSharp.numerics_sound (q := 963 / 10) (by decide +kernel) (by norm_num)
  have hcert : (413 / 15 : ℚ) < ButheSharp.liLo (963 / 10) - ButheSharp.bandHi (963 / 10) :=
    by decide +kernel
  have hcert' : ((413 / 15 : ℚ) : ℝ) <
      ((ButheSharp.liLo (963 / 10) - ButheSharp.bandHi (963 / 10) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hcert
  push_cast at hcert'
  norm_num at h hcert'
  unfold lowerEdge
  linarith only [h.1, h.2.2.2, hcert']

private lemma count_le_li_on_gap {x : ℝ} (hx : x ∈ Ioo 89 97) :
    (413 / 15 : ℝ) ≤ IEANTN.li x := by
  have h := (ButheSharp.numerics_sound (q := 89) (by decide +kernel) (by norm_num)).1
  have hc : ((413 / 15 : ℚ) : ℝ) ≤ (ButheSharp.liLo 89 : ℝ) := Rat.cast_le.mpr (by decide +kernel)
  push_cast at hc
  norm_num at h
  have hm := ButheSharp.shiftedEnvelope_mono (factor := 0) (by norm_num)
    (by norm_num : (89 : ℝ) ∈ Icc 59 5000)
    (show x ∈ Icc (59 : ℝ) 5000 from ⟨by linarith [hx.1], by linarith [hx.2]⟩) hx.1.le
  have hm' : IEANTN.li 89 ≤ IEANTN.li x := by simpa only [zero_mul, sub_zero] using hm
  exact hc.trans (h.trans hm')

/-- In the original small range, the inequality fails precisely on
the open interval from the crossing point to the prime 97. -/
theorem printed_midpoint_band_exception_interval :
    ∃ c ∈ Ioo (96.28 : ℝ) 96.30,
      IEANTN.li c - printedBand c = 413 / 15 ∧
      ∀ x ∈ Ioc (59 : ℝ) 5000,
        (|midpointPrimeCounting x - IEANTN.li x| ≤ printedBand x ↔ x ≤ c ∨ 97 ≤ x) := by
  have hcont : ContinuousOn lowerEdge (Icc (96.28 : ℝ) 96.30) := by
    intro x hx
    exact ((ButheSharp.hasDerivAt_li (by linarith [hx.1])).sub
      (ButheSharp.hasDerivAt_band (by linarith [hx.1]))).continuousAt.continuousWithinAt
  obtain ⟨c, hc, he⟩ :=
    intermediate_value_Icc (by norm_num : (96.28 : ℝ) ≤ 96.30) hcont
      (show (413 / 15 : ℝ) ∈ Icc (lowerEdge 96.28) (lowerEdge 96.30) from
        ⟨lowerEdge_9628.le, lowerEdge_9630.le⟩)
  have hc' : c ∈ Ioo (96.28 : ℝ) 96.30 := by
    constructor
    · refine lt_of_le_of_ne hc.1 fun h ↦ ?_
      rw [← h] at he
      exact lowerEdge_9628.ne he
    · refine lt_of_le_of_ne hc.2 fun h ↦ ?_
      rw [h] at he
      exact lowerEdge_9630.ne he.symm
  refine ⟨c, hc', he, ?_⟩
  intro x hx
  rw [← paperCount_eq_midpointPrimeCounting (by linarith [hx.1]) hx.2]
  by_cases hgap : x ∈ Ioo (89 : ℝ) 97
  · rw [ButheSharp.exceptionalCount hgap, abs_of_nonpos (sub_nonpos.mpr (count_le_li_on_gap hgap)),
      or_iff_left (not_le_of_gt hgap.2)]
    change -(413 / 15 - IEANTN.li x) ≤ ButheSharp.band x ↔ x ≤ c
    have hx' : x ∈ Icc (59 : ℝ) 5000 := ⟨hx.1.le, hx.2⟩
    have hc'' : c ∈ Icc (59 : ℝ) 5000 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
    constructor
    · intro h
      by_contra! hxc
      have hlt := lowerEdge_strictMono hc'' hx' hxc
      rw [he] at hlt
      unfold lowerEdge at hlt
      linarith
    · intro hxc
      have hl := lowerEdge_strictMono.monotoneOn hx' hc'' hxc
      rw [he] at hl
      unfold lowerEdge at hl
      linarith
  · have hgood := ButheSharp.bound_outside_exception hx hgap
    have hside : x ≤ c ∨ 97 ≤ x := by
      by_cases hr : 97 ≤ x
      · exact Or.inr hr
      · have hl : x ≤ 89 := le_of_not_gt fun h ↦ hgap ⟨h, lt_of_not_ge hr⟩
        exact Or.inl (by linarith [hc.1])
    exact ⟨fun _ ↦ hside, fun _ ↦ hgood⟩

/-- Below one the right-hand side is negative for every positive argument. -/
theorem printed_midpoint_band_fails_below_one {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    ¬ |midpointPrimeCounting x - IEANTN.li x| ≤ printedBand x := by
  have hb : printedBand x < 0 := by
    unfold printedBand
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sqrt_pos.2 hx) (log_neg hx h1))
      (by positivity)
  exact fun h ↦ (not_lt_of_ge ((abs_nonneg _).trans h)) hb

#print axioms printed_midpoint_band_fails_below_one
#print axioms printed_midpoint_band_exception_interval

end ButheTail
