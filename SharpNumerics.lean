/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import SharpIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Nat.Sqrt

/-! Rational enclosures for the real-valued quantities at certificate endpoints. -/

open Real Set Finset
namespace ButheSharp

private def scale : ℚ := 10000000000

private def roundDown (q : ℚ) : ℚ := (⌊q * scale⌋ : ℤ) / scale
private def roundUp (q : ℚ) : ℚ := roundDown q + 1 / scale

private theorem roundDown_le (q : ℚ) : roundDown q ≤ q := by
  rw [roundDown, div_le_iff₀ (by norm_num [scale])]
  exact Int.floor_le _

private theorem le_roundUp (q : ℚ) : q ≤ roundUp q := by
  unfold roundUp roundDown
  rw [← add_div, le_div_iff₀ (by norm_num [scale])]
  exact (Int.lt_floor_add_one _).le

private def logSeries {R : Type*} [Field R] (z : R) : R :=
  ∑ j ∈ range 16, z ^ (2 * j + 1) / (2 * (j : R) + 1)

private def logCoreLo (r : ℚ) : ℚ := 2 * logSeries ((r - 1) / (r + 1))

private def logCoreHi (r : ℚ) : ℚ :=
  let z := (r - 1) / (r + 1)
  logCoreLo r + 2 * z ^ 33 / (1 - z ^ 2)

private theorem logCore_sound {r : ℚ} (hr : 1 ≤ r) :
    (logCoreLo r : ℝ) ≤ Real.log r ∧ Real.log r ≤ (logCoreHi r : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let z : ℝ := ((r : ℝ) - 1) / (r + 1)
  have hz₀ : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz₁ : z < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have heq : (1 + z) / (1 - z) = (r : ℝ) := by
    have hp : (r : ℝ) + 1 ≠ 0 := by linarith
    have hq : 1 - z ≠ 0 := by linarith
    unfold z at hq ⊢
    field_simp
    ring
  have hlo := Real.sum_range_le_log_div hz₀ hz₁ 16
  have hhi := Real.log_div_le_sum_range_add hz₀ hz₁ 16
  rw [heq] at hlo hhi
  simp only [logCoreLo, logCoreHi, logSeries, Rat.cast_mul, Rat.cast_sub, Rat.cast_add,
    Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast, Rat.cast_sum]
  change 2 * logSeries z ≤ Real.log r ∧
    Real.log r ≤ 2 * logSeries z + 2 * z ^ 33 / (1 - z ^ 2)
  change logSeries z ≤ 1 / 2 * Real.log r at hlo
  change 1 / 2 * Real.log r ≤ logSeries z + z ^ 33 / (1 - z ^ 2) at hhi
  constructor
  · linarith
  · rw [mul_div_assoc]
    linarith

private def logTwoLo : ℚ := 693147180559 / 1000000000000
private def logTwoHi : ℚ := 693147180560 / 1000000000000

private theorem logTwo_sound : (logTwoLo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (logTwoHi : ℝ) := by
  have h := logCore_sound (r := 2) (by norm_num)
  have hlo : logTwoLo ≤ logCoreLo 2 := by decide +kernel
  have hhi : logCoreHi 2 ≤ logTwoHi := by decide +kernel
  norm_num at h
  exact ⟨(by exact_mod_cast hlo : (logTwoLo : ℝ) ≤ (logCoreLo 2 : ℝ)).trans h.1,
    h.2.trans (by exact_mod_cast hhi)⟩

private def logShift (q : ℚ) : ℕ := (⌊q⌋ : ℤ).toNat.log2
private def logReduced (q : ℚ) : ℚ := q / (2 : ℚ) ^ logShift q
/-- The rational input to the logarithm enclosure has a valid lower normalization. -/
def logInputOK (q : ℚ) : Bool := decide (1 ≤ logReduced q)

def logLo (q : ℚ) : ℚ :=
  roundDown (logShift q * logTwoLo + logCoreLo (logReduced q))

def logHi (q : ℚ) : ℚ :=
  roundUp (logShift q * logTwoHi + logCoreHi (logReduced q))

theorem log_sound {q : ℚ} (hq : logInputOK q = true) :
    (logLo q : ℝ) ≤ Real.log q ∧ Real.log q ≤ (logHi q : ℝ) := by
  have hnorm : 1 ≤ logReduced q := of_decide_eq_true hq
  have hr := logCore_sound hnorm
  have hp : (0 : ℝ) < (2 : ℝ) ^ logShift q := by positivity
  have hred : (1 : ℝ) ≤ (logReduced q : ℝ) := by exact_mod_cast hnorm
  have hqeq : (q : ℝ) = (logReduced q : ℝ) * (2 : ℝ) ^ logShift q := by
    push_cast [logReduced]
    field_simp
  have hlog : Real.log q = Real.log (logReduced q : ℝ) + logShift q * Real.log 2 := by
    conv_lhs => rw [hqeq]
    rw [Real.log_mul (by linarith) hp.ne', Real.log_pow]
  have hlo := (by exact_mod_cast roundDown_le (logShift q * logTwoLo + logCoreLo (logReduced q)) :
    (logLo q : ℝ) ≤ (logShift q * logTwoLo + logCoreLo (logReduced q) : ℚ))
  have hhi := (by exact_mod_cast le_roundUp (logShift q * logTwoHi + logCoreHi (logReduced q)) :
    ((logShift q * logTwoHi + logCoreHi (logReduced q) : ℚ) : ℝ) ≤ (logHi q : ℝ))
  push_cast at hlo hhi
  rw [hlog]
  have hs : 0 ≤ (logShift q : ℝ) := by positivity
  have hleft := mul_le_mul_of_nonneg_left logTwo_sound.1 hs
  have hright := mul_le_mul_of_nonneg_left logTwo_sound.2 hs
  constructor
  · exact hlo.trans (by linarith [hr.1])
  · exact (show Real.log (logReduced q : ℝ) + logShift q * Real.log 2 ≤
      (logShift q : ℝ) * (logTwoHi : ℝ) + (logCoreHi (logReduced q) : ℝ) by
      linarith [hr.2]).trans hhi

private theorem cast_poly (q : ℚ) :
    ((logIntegralPoly q : ℚ) : ℝ) = logIntegralPoly (q : ℝ) := by
  simp [logIntegralPoly, Rat.cast_sum]

private theorem poly_mono {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    logIntegralPoly u ≤ logIntegralPoly v := by
  unfold logIntegralPoly
  exact sum_le_sum fun k _ ↦ by gcongr

private def baseLo : ℚ := logLo 10 + logIntegralPoly (-10 : ℚ)
private def baseHi : ℚ := logHi 10 + logIntegralPoly (-10 : ℚ)

def liLo (q : ℚ) : ℚ :=
  logLo (logLo q) + logIntegralPoly (logLo q) - baseHi - 1 / 10000
def liHi (q : ℚ) : ℚ :=
  logHi (logHi q) + logIntegralPoly (logHi q) - baseLo + 1 / 10000

private def sqrtLo (q : ℚ) : ℚ := (⌊q * scale ^ 2⌋ : ℤ).toNat.sqrt / scale
private def sqrtHi (q : ℚ) : ℚ := sqrtLo q + 1 / scale

noncomputable def band (x : ℝ) : ℝ := Real.sqrt x * Real.log x / (8 * Real.pi)

def bandLo (q : ℚ) : ℚ := sqrtLo q * logLo q / (8 * 3.1416)
def bandHi (q : ℚ) : ℚ := sqrtHi q * logHi q / (8 * 3.14159)

def numericsOK (q : ℚ) : Bool :=
  logInputOK q && logInputOK (logLo q) && logInputOK (logHi q) &&
    decide (0 < logLo q ∧ 0 ≤ sqrtLo q ∧ sqrtLo q ^ 2 ≤ q ∧ q ≤ sqrtHi q ^ 2)

theorem numerics_sound {q : ℚ} (hq : numericsOK q = true) (hqx : (q : ℝ) ∈ Set.Icc (2 : ℝ) 5000) :
    (liLo q : ℝ) ≤ IEANTN.li q ∧ IEANTN.li q ≤ (liHi q : ℝ) ∧
      (bandLo q : ℝ) ≤ band q ∧ band q ≤ (bandHi q : ℝ) := by
  simp only [numericsOK, Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨hq₀, hql⟩, hqu⟩, hpos, hs0, hsl, hsu⟩ := hq
  have logq := log_sound hq₀
  have logl := log_sound hql
  have logr := log_sound hqu
  have baselog := log_sound (q := 10) (by decide +kernel)
  have hp : (0 : ℝ) < (logLo q : ℝ) := by exact_mod_cast hpos
  have hg := li_enclosure hqx
  rw [abs_le] at hg
  have loLog : (logLo (logLo q) : ℝ) ≤ Real.log (Real.log q) :=
    logl.1.trans (Real.log_le_log hp logq.1)
  have hiLog : Real.log (Real.log q) ≤ (logHi (logHi q) : ℝ) :=
    (Real.log_le_log (hp.trans_le logq.1) logq.2).trans logr.2
  have sl : (sqrtLo q : ℝ) ≤ Real.sqrt q :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hsl)
  have su0 : (0 : ℝ) ≤ (sqrtHi q : ℝ) := by
    unfold sqrtHi
    push_cast
    have hsr : (0 : ℝ) ≤ (sqrtLo q : ℝ) := by exact_mod_cast hs0
    exact add_nonneg hsr (by norm_num [scale])
  have su : Real.sqrt q ≤ (sqrtHi q : ℝ) :=
    (Real.sqrt_le_left su0).2 (by exact_mod_cast hsu)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [liLo, baseHi, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_one, cast_poly, Rat.cast_neg]
    norm_num at baselog
    linarith [poly_mono hp.le logq.1, hg.1, baselog.2]
  · simp only [liHi, baseLo, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_one, cast_poly, Rat.cast_neg]
    norm_num at baselog
    linarith [poly_mono (hp.le.trans logq.1) logq.2, hg.2, baselog.1]
  · simp only [band, bandLo, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_ofScientific]
    have hpi : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
    have hl := hp.le.trans logq.1
    have hnum := mul_le_mul sl logq.1 hp.le (Real.sqrt_nonneg (q : ℝ))
    calc
      _ ≤ Real.sqrt q * Real.log q / (8 * 3.1416) :=
        div_le_div_of_nonneg_right hnum (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_left
        (mul_nonneg (Real.sqrt_nonneg _) hl) (by positivity) (by gcongr)
  · simp only [band, bandHi, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_ofScientific]
    have hpi : (3.14159 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have hl := hp.le.trans logq.1
    have hh := hl.trans logq.2
    have hnum := mul_le_mul su logq.2 hl su0
    calc
      _ ≤ (sqrtHi q : ℝ) * (logHi q : ℝ) / (8 * Real.pi) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg su0 hh) (by norm_num) (by gcongr)

end ButheSharp
