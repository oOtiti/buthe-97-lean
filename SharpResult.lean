/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import SharpCertificate

/-!
# The sharp coefficient in Büthe (7.1) on the small real interval

For `59 < x ≤ 5000`, multiply the right-hand side of (7.1) by the least
possible factor. The only prime-power gap on which the old factor can fail is
`(89, 97)`. The upper inequality on this gap follows from monotonicity of the
shifted logarithmic integral. Its endpoint at `97` gives the limiting sharp
factor. The half-weight value at `97` is checked with the other endpoints.
-/

open Real Set Filter Topology
namespace ButheSharp

/-- The prime-power count throughout the exceptional open gap. -/
private noncomputable abbrev gapCount : ℝ := 413 / 15

private noncomputable def gapRatio (x : ℝ) : ℝ :=
  (IEANTN.li x - gapCount) / band x

/-- The least multiplier of `sqrt x * log x / (8 * π)` on `59 < x ≤ 5000`. -/
noncomputable def sharpCoefficient : ℝ := gapRatio 97

/-- A factor works when it bounds the error at every real argument in the small interval. -/
def Admissible (factor : ℝ) : Prop :=
  ∀ x ∈ Ioc (59 : ℝ) 5000, |paperCount x - IEANTN.li x| ≤ factor * band x

private theorem li_mono : MonotoneOn IEANTN.li (Icc 59 5000) := by
  simpa using shiftedEnvelope_mono (factor := 0) (by norm_num)

private theorem onGap {x : ℝ} (hx : x ∈ Icc 89 97) : x ∈ Icc (59 : ℝ) 5000 :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem checked_li_89 : gapCount < IEANTN.li 89 := by
  have h := (numerics_sound (q := 89) (by decide +kernel) (by norm_num)).1
  have hn : (413 / 15 : ℚ) < liLo 89 := by decide +kernel
  have hn' : ((413 / 15 : ℚ) : ℝ) < (liLo 89 : ℝ) := Rat.cast_lt.mpr hn
  push_cast at hn'
  exact hn'.trans_le (by norm_num at h; exact h)

private theorem gap_li_pos {x : ℝ} (hx : x ∈ Icc 89 97) : 0 < IEANTN.li x - gapCount :=
  sub_pos.mpr (checked_li_89.trans_le (li_mono (by norm_num) (onGap hx) hx.1))

/-- Rational bounds on the exact sharp factor. -/
theorem sharpCoefficient_bounds : 1.081 < sharpCoefficient ∧ sharpCoefficient < 1.082 := by
  have h := numerics_sound (q := 97) (by decide +kernel) (by norm_num)
  norm_num at h
  have hlo : (1081 / 1000 : ℚ) * bandHi 97 < liLo 97 - (413 / 15 : ℚ) := by decide +kernel
  have hhi : liHi 97 - (413 / 15 : ℚ) < (1082 / 1000 : ℚ) * bandLo 97 := by decide +kernel
  have hlo' : (1.081 : ℝ) * (bandHi 97 : ℝ) < (liLo 97 : ℝ) - gapCount := by
    have hcast : ((1081 / 1000 * bandHi 97 : ℚ) : ℝ) <
        ((liLo 97 - 413 / 15 : ℚ) : ℝ) := Rat.cast_lt.mpr hlo
    push_cast at hcast
    norm_num [gapCount] at hcast ⊢
    exact hcast
  have hhi' : (liHi 97 : ℝ) - gapCount < (1.082 : ℝ) * (bandLo 97 : ℝ) := by
    have hcast : ((liHi 97 - 413 / 15 : ℚ) : ℝ) <
        ((1082 / 1000 * bandLo 97 : ℚ) : ℝ) := Rat.cast_lt.mpr hhi
    push_cast at hcast
    norm_num [gapCount] at hcast ⊢
    exact hcast
  have hb := band_pos (x := 97) (by norm_num)
  have hmlo := mul_le_mul_of_nonneg_left h.2.2.2 (by norm_num : (0 : ℝ) ≤ 1.081)
  have hmhi := mul_le_mul_of_nonneg_left h.2.2.1 (by norm_num : (0 : ℝ) ≤ 1.082)
  unfold sharpCoefficient gapRatio
  rw [lt_div_iff₀ hb, div_lt_iff₀ hb]
  constructor <;> linarith [h.1, h.2.1]

private theorem error_is_gapRatio {x : ℝ} (hx : x ∈ Ioo 89 97) :
    |paperCount x - IEANTN.li x| / band x = gapRatio x := by
  have hsign : (413 / 15 : ℝ) - IEANTN.li x < 0 :=
    sub_neg.mpr (sub_pos.mp (gap_li_pos ⟨hx.1.le, hx.2.le⟩))
  rw [exceptionalCount hx, gapRatio, abs_of_neg hsign]
  unfold gapCount
  ring

private theorem sharp_admissible : Admissible sharpCoefficient := by
  intro x hx
  have hb := band_pos (x := x) (by linarith [hx.1])
  by_cases hgap : x ∈ Ioo (89 : ℝ) 97
  · have hx' : x ∈ Icc (59 : ℝ) 5000 := ⟨hx.1.le, hx.2⟩
    have hfactor : sharpCoefficient ≤ 2 := by linarith [sharpCoefficient_bounds.2]
    have hmono := shiftedEnvelope_mono hfactor hx' (by norm_num : (97 : ℝ) ∈ Icc 59 5000)
      hgap.2.le
    have h97 : IEANTN.li 97 - sharpCoefficient * band 97 = gapCount := by
      unfold sharpCoefficient gapRatio
      rw [div_mul_cancel₀ _ (band_pos (x := 97) (by norm_num)).ne']
      ring
    change IEANTN.li x - sharpCoefficient * band x ≤
      IEANTN.li 97 - sharpCoefficient * band 97 at hmono
    rw [h97] at hmono
    have hsign : (413 / 15 : ℝ) - IEANTN.li x < 0 :=
      sub_neg.mpr (sub_pos.mp (gap_li_pos ⟨hgap.1.le, hgap.2.le⟩))
    rw [exceptionalCount hgap, abs_of_neg hsign]
    change IEANTN.li x - sharpCoefficient * band x ≤ (413 / 15 : ℝ) at hmono
    linarith only [hmono]
  · exact (bound_outside_exception hx hgap).trans
      (le_mul_of_one_le_left hb.le (by linarith [sharpCoefficient_bounds.1]))

private theorem sharp_le_of_admissible {c : ℝ} (hc : Admissible c) : sharpCoefficient ≤ c := by
  have hcont : ContinuousAt gapRatio 97 := by
    exact (((hasDerivAt_li (x := 97) (by norm_num)).sub_const gapCount).div
      (hasDerivAt_band (by norm_num)) (band_pos (by norm_num)).ne').continuousAt
  apply le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds :
    𝓝[<] (97 : ℝ) ≤ 𝓝 97))
  filter_upwards [Ioo_mem_nhdsLT (show (89 : ℝ) < 97 by norm_num)] with x hx
  have h := hc x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← error_is_gapRatio hx]
  exact (div_le_iff₀ (band_pos (by linarith [hx.1]))).2 h

/-- Büthe (7.1) on `59 < x ≤ 5000`: the valid factors are exactly those at least
`(li(97) - 413/15) / (sqrt 97 * log 97 / (8π))`. -/
theorem admissible_iff (c : ℝ) : Admissible c ↔ sharpCoefficient ≤ c := by
  refine ⟨sharp_le_of_admissible, ?_⟩
  intro hc x hx
  exact (sharp_admissible x hx).trans (mul_le_mul_of_nonneg_right hc
    (band_pos (by linarith [hx.1])).le)

theorem sharpCoefficient_isLeast : IsLeast {c | Admissible c} sharpCoefficient :=
  ⟨sharp_admissible, fun _ hc ↦ sharp_le_of_admissible hc⟩

/-- The known counterexample to the printed factor, with kernel-checked numerical bounds. -/
theorem original_factor_fails_at_96_9 :
    band 96.9 < |paperCount 96.9 - IEANTN.li 96.9| := by
  have hs := numerics_sound (q := 969 / 10) (by decide +kernel) (by norm_num)
  have hraw : bandHi (969 / 10) < liLo (969 / 10) - (413 / 15 : ℚ) := by decide +kernel
  have h : (bandHi (969 / 10) : ℝ) < (liLo (969 / 10) : ℝ) - (413 / 15 : ℝ) := by
    have hcast : (bandHi (969 / 10) : ℝ) < ((liLo (969 / 10) - 413 / 15 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hraw
    push_cast at hcast
    exact hcast
  norm_num at hs
  rw [exceptionalCount (by norm_num : (96.9 : ℝ) ∈ Ioo 89 97), abs_of_neg]
  · linarith [hs.1, hs.2.2.2]
  · linarith [hs.1, hs.2.2.2, band_pos (x := 96.9) (by norm_num)]

#print axioms sharpCoefficient_isLeast
#print axioms sharpCoefficient_bounds
#print axioms original_factor_fails_at_96_9

end ButheSharp
