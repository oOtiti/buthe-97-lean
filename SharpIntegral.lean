/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import LogIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
An explicit enclosure for the principal-value logarithmic integral.
We use the pole-subtraction identity of Teddy Tennant in `LogIntegral`. The polynomial
below is the integral of the first 60 terms of `(exp u - 1) / u`.
-/

open Real Set Filter Topology MeasureTheory Finset
open scoped Nat
namespace ButheSharp

set_option maxRecDepth 2000

private noncomputable abbrev cutoff : ℝ := Real.exp (-10)

def logIntegralPoly {R : Type*} [Field R] (u : R) : R :=
  ∑ k ∈ range 60, u ^ (k + 1) / ((k + 1 : ℕ) : R) / ((k + 1).factorial : R)

private noncomputable def expPoly (u : ℝ) : ℝ := ∑ k ∈ range 61, u ^ k / (k.factorial : ℝ)

private theorem hasDerivAt_poly (u : ℝ) (hu : u ≠ 0) :
    HasDerivAt (logIntegralPoly (R := ℝ)) ((expPoly u - 1) / u) u := by
  have hd : ∀ k ∈ range 60,
      HasDerivAt (fun v : ℝ ↦ v ^ (k + 1) / ((k + 1 : ℕ) : ℝ) /
        ((k + 1).factorial : ℝ)) (u ^ k / ((k + 1).factorial : ℝ)) u := by
    intro k _
    have hn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert (((hasDerivAt_id u).pow (k + 1)).div_const
      ((k + 1 : ℕ) : ℝ)).div_const ((k + 1).factorial : ℝ) using 1 <;> first
      | rfl
      | (simp [id, Nat.cast_add]; field_simp [hn])
  have he : expPoly u = (∑ k ∈ range 60, u ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1 := by
    unfold expPoly
    rw [show 61 = 60 + 1 by decide, Finset.sum_range_succ']
    simp [add_comm]
  have hderiv : (expPoly u - 1) / u = ∑ k ∈ range 60, u ^ k / ((k + 1).factorial : ℝ) := by
    rw [he, add_sub_cancel_right, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro k _
    rw [pow_succ]
    field_simp
  rw [hderiv]
  unfold logIntegralPoly
  exact HasDerivAt.sum hd

theorem exp_ten_gt : (20000 : ℝ) < Real.exp 10 := by
  have h := Real.sum_le_exp_of_nonneg (x := 10) (by norm_num) 16
  have hs : (20000 : ℝ) < ∑ k ∈ range 16, (10 : ℝ) ^ k / (k.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hs.trans_le h

private theorem cutoff_bounds : (0 : ℝ) < cutoff ∧ cutoff < 1 / 20000 := by
  refine ⟨Real.exp_pos _, ?_⟩
  unfold cutoff
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).2 exp_ten_gt

private noncomputable def primitive (t : ℝ) : ℝ :=
  Real.log (Real.log t / (t - 1)) + logIntegralPoly (Real.log t)

private theorem continuousAt_primitive_one : ContinuousAt primitive 1 := by
  have h : Tendsto (fun t : ℝ ↦ Real.log t / (t - 1)) (𝓝[≠] 1) (𝓝 1) := by
    simpa [slope_fun_def_field] using (Real.hasDerivAt_log one_ne_zero).tendsto_slope
  have hp : Continuous (logIntegralPoly (R := ℝ)) := by
    unfold logIntegralPoly
    fun_prop
  have hl := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp h
  have hs := (hp.continuousAt.comp (Real.continuousAt_log (x := 1) one_ne_zero)).tendsto
  rw [continuousAt_iff_punctured_nhds]
  unfold primitive
  simpa [primitive, Function.comp_def] using hl.add (hs.mono_left nhdsWithin_le_nhds)

private noncomputable def residual (t : ℝ) : ℝ :=
  (Real.exp (Real.log t) - expPoly (Real.log t)) / (t * Real.log t)

private theorem hasDerivAt_primitive {t : ℝ} (ht : 0 < t) (ht' : t ≠ 1) :
    HasDerivAt primitive (ButheNumerics.v2.Dev.g t - residual t) t := by
  have hlog : Real.log t ≠ 0 := by
    intro h
    have := Real.exp_log ht
    rw [h, Real.exp_zero] at this
    exact ht' this.symm
  have hd := Real.hasDerivAt_log ht.ne'
  have hsub : HasDerivAt (fun v : ℝ ↦ v - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have he := (hd.div hsub (sub_ne_zero.mpr ht')).log (div_ne_zero hlog (sub_ne_zero.mpr ht'))
  have hp := (hasDerivAt_poly (Real.log t) hlog).comp t hd
  convert he.add hp using 1 <;> first
    | rfl
    | (simp only [ButheNumerics.v2.Dev.g, residual, Real.exp_log ht, Pi.div_apply]
       field_simp
       ring)

private theorem abs_residual_le {t : ℝ} (ht : t ∈ Icc cutoff 5000) :
    |residual t| ≤ 1 / 1000000000 := by
  have ht0 := cutoff_bounds.1.trans_le ht.1
  have htu : |Real.log t| ≤ 10 := by
    rw [abs_le]
    exact ⟨by simpa using Real.log_le_log cutoff_bounds.1 ht.1,
      (Real.log_le_iff_le_exp ht0).2 (ht.2.trans (by linarith [exp_ten_gt]))⟩
  by_cases hz : Real.log t = 0
  · simp [residual, hz]
  have habs : 0 < |Real.log t| := abs_pos.mpr hz
  have hcx : ‖(Real.log t : ℂ)‖ / (61 + 1 : ℕ) ≤ 1 / 2 := by
    simp only [Complex.norm_real]
    norm_num
    linarith
  have htail : |Real.exp (Real.log t) - expPoly (Real.log t)| ≤
      |Real.log t| ^ 61 / (61 ! : ℕ) * 2 := by
    simpa [expPoly, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      ← Complex.ofReal_sum, ← Complex.ofReal_exp, ← Complex.ofReal_sub] using
      (Complex.exp_bound' (x := (Real.log t : ℂ)) (n := 61) hcx)
  have hsmall : 2 * (10 : ℝ) ^ 60 / (61 ! : ℕ) * 3 ^ 10 ≤ 1 / 1000000000 := by
    norm_num [Nat.factorial]
  have htinv : t⁻¹ ≤ (3 : ℝ)^10 := by
    calc
      t⁻¹ ≤ cutoff⁻¹ := inv_anti₀ cutoff_bounds.1 ht.1
      _ = Real.exp 10 := by simp [Real.exp_neg]
      _ ≤ 3 ^ 10 := by
        rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        gcongr
        linarith [Real.exp_one_lt_d9]
  rw [residual, abs_div, abs_mul, abs_of_pos ht0]
  calc
    _ ≤ (|Real.log t| ^ 61 / (61 ! : ℕ) * 2) / (t * |Real.log t|) :=
      div_le_div_of_nonneg_right htail (by positivity)
    _ = (2 * |Real.log t| ^ 60 / (61 ! : ℕ)) * t⁻¹ := by
      rw [show (61 : ℕ) = 60 + 1 by decide, pow_succ]
      field_simp
    _ ≤ (2 * (10 : ℝ) ^ 60 / (61 ! : ℕ)) * 3 ^ 10 := by gcongr
    _ ≤ _ := hsmall

theorem li_enclosure {x : ℝ} (hx : x ∈ Set.Icc (2 : ℝ) 5000) :
    |IEANTN.li x - (Real.log (Real.log x) + logIntegralPoly (Real.log x)
      - (Real.log 10 + logIntegralPoly (-10 : ℝ)))| ≤ 1 / 10000 := by
  let g := ButheNumerics.v2.Dev.g
  have hc := cutoff_bounds
  have hcx : cutoff ≤ x := by linarith [hx.1, hc.2]
  have hco : cutoff ≤ 1 := by linarith [hc.2]
  have hox : 1 ≤ x := by linarith [hx.1]
  have hrI : IntervalIntegrable residual volume cutoff x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcx]
    apply Measure.integrableOn_of_bounded (M := 1 / 1000000000) (by simp)
    · exact (show Measurable residual by unfold residual expPoly; fun_prop).aestronglyMeasurable
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        simpa [Real.norm_eq_abs] using abs_residual_le ⟨ht.1.le, ht.2.trans hx.2⟩
  have hgI : IntervalIntegrable g volume cutoff x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcx]
    exact (ButheNumerics.v2.Dev.integrableOn_g x).mono_set (Ioc_subset_Ioc_left hc.1.le)
  have hcont : ContinuousOn primitive (Icc cutoff x) := by
    intro t ht
    by_cases ht' : t = 1
    · subst t; exact continuousAt_primitive_one.continuousWithinAt
    · exact (hasDerivAt_primitive (hc.1.trans_le ht.1) ht').continuousAt.continuousWithinAt
  have hleft : IntervalIntegrable (fun t ↦ g t - residual t) volume cutoff 1 :=
    (hgI.sub hrI).mono_set (by rw [uIcc_of_le hco, uIcc_of_le hcx]; exact Icc_subset_Icc_right hox)
  have hright : IntervalIntegrable (fun t ↦ g t - residual t) volume 1 x :=
    (hgI.sub hrI).mono_set (by rw [uIcc_of_le hox, uIcc_of_le hcx]; exact Icc_subset_Icc_left hco)
  have hFTC : (∫ t in cutoff..x, g t - residual t) = primitive x - primitive cutoff := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hco
      (hcont.mono (Icc_subset_Icc_right hox))
      (fun t ht ↦ hasDerivAt_primitive (hc.1.trans ht.1) ht.2.ne) hleft,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hox
      (hcont.mono (Icc_subset_Icc_left hco))
      (fun t ht ↦ hasDerivAt_primitive (by linarith [ht.1]) ht.1.ne') hright]
    ring
  rw [intervalIntegral.integral_sub hgI hrI] at hFTC
  have hR : |∫ t in cutoff..x, residual t| ≤ 1 / 200000 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ) / 1000000000)
      (f := residual) (a := cutoff) (b := x) fun t ht ↦ by
        rw [uIoc_of_le hcx] at ht
        simpa [Real.norm_eq_abs] using abs_residual_le ⟨ht.1.le, ht.2.trans hx.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcx)] at h
    linarith [hx.2, hc.1]
  have hgsplit :
      (∫ t in Ioc 0 x, g t) = (∫ t in Ioc 0 cutoff, g t) + ∫ t in cutoff..x, g t := by
    have hd : Disjoint (Ioc (0 : ℝ) cutoff) (Ioc cutoff x) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_lt_of_ge h₁.2) h₂.1
    rw [intervalIntegral.integral_of_le hcx, ← setIntegral_union hd
      measurableSet_Ioc (ButheNumerics.v2.Dev.integrableOn_g cutoff)
      (hgI.1)]
    rw [Ioc_union_Ioc_eq_Ioc hc.1.le hcx]
  have hg0 : 0 ≤ ∫ t in Ioc 0 cutoff, g t := integral_nonneg_of_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      (ButheNumerics.v2.Dev.g_mem_Icc ht.1).1)
  have hg1 : (∫ t in Ioc 0 cutoff, g t) ≤ cutoff := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := g)
      (s := Ioc 0 cutoff) (C := 1) measure_Ioc_lt_top fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ButheNumerics.v2.Dev.g_mem_Icc ht.1).1]
      exact (ButheNumerics.v2.Dev.g_mem_Icc ht.1).2
    simpa [Real.norm_eq_abs, abs_of_nonneg hg0, Real.volume_real_Ioc_of_le hc.1.le] using h
  have ha1 : 0 < 1 - cutoff := by linarith [hc.2]
  have hlog0 : Real.log (1 - cutoff) ≤ 0 := Real.log_nonpos ha1.le (by linarith [hc.1])
  have hinv : (1 - cutoff)⁻¹ ≤ 1 + 1 / 19000 := by
    rw [← one_div, div_le_iff₀ ha1]
    linarith [hc.2]
  have hlog1 : -(1 / 19000 : ℝ) ≤ Real.log (1 - cutoff) := by
    linarith [Real.one_sub_inv_le_log_of_pos ha1]
  have hpx : 0 < x - 1 := by linarith [hx.1]
  have hlx : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
  have hpa : cutoff - 1 ≠ 0 := by linarith
  have hexpand : Real.log (x - 1) + primitive x - primitive cutoff =
      Real.log (Real.log x) + logIntegralPoly (Real.log x)
        - (Real.log 10 + logIntegralPoly (-10 : ℝ)) + Real.log (1 - cutoff) := by
    unfold primitive
    have halog : Real.log cutoff = -10 := Real.log_exp _
    rw [Real.log_div hlx.ne' hpx.ne', halog, Real.log_div (by norm_num) hpa,
      Real.log_neg_eq_log,
      show cutoff - 1 = -(1 - cutoff) by ring, Real.log_neg_eq_log]
    ring
  rw [ButheNumerics.v2.Dev.li_eq hx.1, hgsplit]
  change |Real.log (x - 1) + ((∫ t in Ioc 0 cutoff, g t) + ∫ t in cutoff..x, g t) - _| ≤ _
  rw [abs_le] at hR ⊢
  constructor <;> linarith [hFTC, hexpand, hR.1, hR.2, hg0, hg1, hc.2, hlog0, hlog1]

theorem hasDerivAt_li {x : ℝ} (hx : 2 < x) :
    HasDerivAt IEANTN.li (1 / Real.log x) x := by
  let g := ButheNumerics.v2.Dev.g
  have h0 : 0 ≤ x := by linarith
  have hgI : IntervalIntegrable g volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0]
    exact ButheNumerics.v2.Dev.integrableOn_g x
  have hx' : x - 1 ≠ 0 := by linarith
  have hc : ContinuousAt g x := by
    unfold g ButheNumerics.v2.Dev.g
    fun_prop (disch := first | exact hx' | exact (Real.log_pos (by linarith)).ne' | linarith)
  have hmg : StronglyMeasurableAtFilter g (𝓝 x) :=
    ButheNumerics.v2.Dev.measurable_g.aestronglyMeasurable.stronglyMeasurableAtFilter
  have hi := intervalIntegral.integral_hasDerivAt_right hgI hmg hc
  have hl := ((hasDerivAt_id x).sub_const 1).log hx'
  have h := hl.add hi
  have h' : HasDerivAt (fun z : ℝ ↦ Real.log (z - 1) + ∫ t in (0 : ℝ)..z, g t)
      (1 / Real.log x) x := by
    convert h using 1 <;> first | rfl | simp [g, ButheNumerics.v2.Dev.g, id]
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with z hz
  change 2 < z at hz
  rw [ButheNumerics.v2.Dev.li_eq hz.le, intervalIntegral.integral_of_le (by linarith [hz])]

end ButheSharp
