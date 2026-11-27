/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex (AI-assisted)
-/
import Mathlib.NumberTheory.Chebyshev
import LogIntegral

/-!
# Analytic transfer from Chebyshev's psi to Riemann prime counting

The right-continuous counting functions agree with the IEANTN vocabulary.
We first relate the root-indexed count to a von Mangoldt sum, then apply
Abel summation with the weight `1 / log`. The resulting inequality is
uniform in the upper endpoint.
-/

open Real Finset MeasureTheory intervalIntegral Filter
open scoped Nat Topology

namespace ButheTail

/-- At a prime power p^k the von Mangoldt quotient is exactly 1/k. -/
lemma prime_power_weight {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ArithmeticFunction.vonMangoldt (p ^ k) / log (↑(p ^ k) : ℝ) = 1 / (k : ℝ) := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  have hpLog : log (p : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
  field_simp

/-- Match the repository's root-indexed count to the weights for Abel summation. -/
theorem riemannPrimeCounting_eq_vonMangoldt_sum {x : ℝ} (hx : 2 ≤ x) :
    IEANTN.riemannPrimeCounting x =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / log (n : ℝ) := by
  let N := ⌊log x / log 2⌋₊
  let term (k : ℕ) := IEANTN.primeCounting (x ^ (1 / (k + 1 : ℝ))) / (k + 1 : ℝ)
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hzero (k : ℕ) (hk : k ∉ range N) : term k = 0 := by
    have hkN : N ≤ k := Nat.le_of_not_gt (fun h ↦ hk (mem_range.mpr h))
    have hlt : log x / log 2 < (k + 1 : ℝ) := by
      have hk' : (⌊log x / log 2⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
      linarith [Nat.lt_floor_add_one (log x / log 2)]
    have hlogx : log x < (k + 1 : ℝ) * log 2 := (div_lt_iff₀ hlog2).mp hlt
    have hroot : x ^ (1 / (k + 1 : ℝ)) < 2 := by
      apply (log_lt_log_iff (rpow_pos_of_pos hx0 _) (by norm_num)).mp
      rw [log_rpow hx0, mul_comm (1 / (k + 1 : ℝ)), mul_one_div, div_lt_iff₀ (by positivity)]
      simpa only [mul_comm] using hlogx
    have hfloor : ⌊x ^ (1 / (k + 1 : ℝ))⌋₊ < 2 :=
      (Nat.floor_lt (rpow_nonneg hx0.le _)).mpr hroot
    have hz : Nat.primeCounting ⌊x ^ (1 / (k + 1 : ℝ))⌋₊ = 0 :=
      Nat.primeCounting_eq_zero_iff.mpr (by omega)
    dsimp only [term, IEANTN.primeCounting]
    rw [hz, Nat.cast_zero, zero_div]
  have hterms : IEANTN.riemannPrimeCounting x = ∑ k ∈ range N, term k := by
    unfold IEANTN.riemannPrimeCounting
    exact tsum_eq_sum hzero
  have hcounts (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
      (∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        ArithmeticFunction.vonMangoldt (p ^ k) / log (↑(p ^ k) : ℝ)) =
      IEANTN.primeCounting (x ^ ((1 : ℝ) / k)) / (k : ℝ) := by
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hpw : (∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        ArithmeticFunction.vonMangoldt (p ^ k) / log (↑(p ^ k) : ℝ)) =
        ∑ _p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with _p.Prime, (1 / (k : ℝ)) := by
      refine sum_congr rfl fun p hp ↦ prime_power_weight (mem_filter.mp hp).2 hk1
    rw [hpw, sum_const, ← Finset.Icc_add_one_left_eq_Ioc, zero_add,
      ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
    simp [IEANTN.primeCounting, nsmul_eq_mul, div_eq_mul_inv]
  rw [hterms]
  symm
  calc
    _ = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with IsPrimePow n,
        ArithmeticFunction.vonMangoldt n / log (n : ℝ) := by
      rw [sum_filter]
      exact sum_congr rfl fun n _ ↦ by
        by_cases h : IsPrimePow n
        · simp [h]
        · simp [h, ArithmeticFunction.vonMangoldt_apply]
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        ArithmeticFunction.vonMangoldt (p ^ k) / log (↑(p ^ k) : ℝ) :=
      Chebyshev.sum_PrimePow_eq_sum_sum _ hx0.le
    _ = ∑ k ∈ Finset.Icc 1 N, IEANTN.primeCounting (x ^ ((1 : ℝ) / k)) / (k : ℝ) :=
      sum_congr rfl hcounts
    _ = ∑ k ∈ range N, term k := by
      have hs : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
        ext k
        simp
      rw [hs, sum_Ico_eq_sum_range]
      simp [term, Nat.cast_add, Nat.cast_one, add_comm]

/-- Each logarithmic von Mangoldt weight lies in [0, 1]. -/
lemma count_nonneg_le_self {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ IEANTN.riemannPrimeCounting x ∧ IEANTN.riemannPrimeCounting x ≤ x := by
  rw [riemannPrimeCounting_eq_vonMangoldt_sum hx]
  have hweight (n : ℕ) (hn : n ∈ Finset.Ioc 0 ⌊x⌋₊) :
      0 ≤ ArithmeticFunction.vonMangoldt n / log (n : ℝ) ∧
        ArithmeticFunction.vonMangoldt n / log (n : ℝ) ≤ 1 := by
    have hn0 := (mem_Ioc.mp hn).1
    by_cases hn1 : n = 1
    · subst n
      simp
    · have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
      exact ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog.le,
        (div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log⟩
  refine ⟨sum_nonneg (fun n hn ↦ (hweight n hn).1), ?_⟩
  calc
    _ ≤ ∑ _n ∈ Finset.Ioc 0 ⌊x⌋₊, (1 : ℝ) := sum_le_sum (fun n hn ↦ (hweight n hn).2)
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le (by linarith)

/-- A coarse analytic bound from the pole-subtraction representation of li. -/
lemma li_nonneg_le_twice_self {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ IEANTN.li x ∧ IEANTN.li x ≤ 2 * x := by
  let g := ButheNumerics.v2.Dev.g
  have hx0 : 0 ≤ x := by linarith
  have hi0 : 0 ≤ ∫ t in Set.Ioc 0 x, g t := integral_nonneg_of_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      (ButheNumerics.v2.Dev.g_mem_Icc ht.1).1)
  have hi1 : (∫ t in Set.Ioc 0 x, g t) ≤ x := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := g)
      (s := Set.Ioc 0 x) (C := 1) measure_Ioc_lt_top fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ButheNumerics.v2.Dev.g_mem_Icc ht.1).1]
      exact (ButheNumerics.v2.Dev.g_mem_Icc ht.1).2
    simpa [Real.norm_eq_abs, abs_of_nonneg hi0, Real.volume_real_Ioc_of_le hx0] using h
  have hl0 : 0 ≤ log (x - 1) := log_nonneg (by linarith)
  have hl1 : log (x - 1) ≤ x - 1 - 1 := log_le_sub_one_of_pos (by linarith)
  rw [ButheNumerics.v2.Dev.li_eq hx]
  change 0 ≤ log (x - 1) + (∫ t in Set.Ioc 0 x, g t) ∧
    log (x - 1) + (∫ t in Set.Ioc 0 x, g t) ≤ 2 * x
  constructor <;> linarith

private lemma continuous_kernel {a x : ℝ} (ha : 1 < a) (hax : a ≤ x) :
    ContinuousOn (fun t : ℝ ↦ (t * log t ^ 2)⁻¹) (Set.uIcc a x) := by
  rw [Set.uIcc_of_le hax]
  intro t ht
  have ht1 : 1 < t := ha.trans_le ht.1
  have ht0 : t ≠ 0 := by linarith
  have htLog : log t ≠ 0 := (log_pos ht1).ne'
  have hne : t * log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero _ htLog)
  fun_prop

private lemma psi_kernel_integrable {a x : ℝ} (ha : 1 < a) (hax : a ≤ x) :
    IntervalIntegrable (fun t ↦ Chebyshev.psi t / (t * log t ^ 2)) volume a x := by
  simpa [div_eq_mul_inv] using
    Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (continuous_kernel ha hax)

private lemma psi_error_kernel_integrable {a x : ℝ} (ha : 1 < a) (hax : a ≤ x) :
    IntervalIntegrable (fun t ↦ (Chebyshev.psi t - t) / (t * log t ^ 2)) volume a x := by
  simpa [div_eq_mul_inv] using
    (Chebyshev.psi_mono.intervalIntegrable.sub
      (continuous_id.intervalIntegrable (μ := volume) a x)).mul_continuousOn
        (continuous_kernel ha hax)

private lemma psi_sum_Icc (x : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi x := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, Chebyshev.psi]
  simp

private lemma j_from_two {x : ℝ} (hx : 2 ≤ x) :
    IEANTN.riemannPrimeCounting x = Chebyshev.psi x / log x +
      ∫ t in (2 : ℝ)..x, Chebyshev.psi t / (t * log t ^ 2) := by
  rw [riemannPrimeCounting_eq_vonMangoldt_sum hx]
  have hs : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / log (n : ℝ)) =
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (log (n : ℝ))⁻¹ * ArithmeticFunction.vonMangoldt n := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    simp [div_eq_mul_inv, mul_comm]
  rw [hs, sum_mul_eq_sub_integral_mul₁ ArithmeticFunction.vonMangoldt
    (f := fun t ↦ (log t)⁻¹) (by simp) (by simp),
    ← intervalIntegral.integral_of_le hx, psi_sum_Icc]
  · have hi : (∫ t in (2 : ℝ)..x,
        deriv (fun z ↦ (log z)⁻¹) t * Chebyshev.psi t) =
        -(∫ t in (2 : ℝ)..x, Chebyshev.psi t / (t * log t ^ 2)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [deriv_inv_log_apply]
        ring
    simp_rw [psi_sum_Icc, hi]
    ring
  · intro t ht
    have h0 : t ≠ 0 := by linarith [ht.1]
    have hl : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    fun_prop
  · refine ContinuousOn.integrableOn_Icc ?_
    intro t ht
    have h0 : t ≠ 0 := by linarith [ht.1]
    have hl : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    refine ContinuousWithinAt.congr ?_ (fun _ _ ↦ deriv_inv_log_apply) deriv_inv_log_apply
    have hne : log t ^ 2 ≠ 0 := pow_ne_zero _ hl
    exact ContinuousAt.continuousWithinAt (by fun_prop)

private lemma continuous_log_inv_pow {a x : ℝ} (ha : 1 < a) (hax : a ≤ x) (k : ℕ) :
    ContinuousOn (fun t : ℝ ↦ 1 / log t ^ k) (Set.uIcc a x) := by
  rw [Set.uIcc_of_le hax]
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hne : log t ^ k ≠ 0 := pow_ne_zero _ (log_pos (ha.trans_le ht.1)).ne'
  fun_prop

/-- When the endpoints are above the pole, subtraction cancels the singular part. -/
private lemma li_sub_eq_integral {a x : ℝ} (ha : 2 < a) (hax : a ≤ x) :
    IEANTN.li x - IEANTN.li a = ∫ t in a..x, 1 / log t := by
  let g := ButheNumerics.v2.Dev.g
  have ha0 : 0 ≤ a := by linarith
  have hx0 : 0 ≤ x := ha0.trans hax
  have hint (y : ℝ) (hy : 0 ≤ y) : IntervalIntegrable g volume 0 y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
    exact ButheNumerics.v2.Dev.integrableOn_g y
  have hs := intervalIntegral.integral_interval_sub_left (hint x hx0) (hint a ha0)
  have hc : ContinuousOn (fun t : ℝ ↦ 1 / (t - 1)) (Set.uIcc a x) := by
    rw [Set.uIcc_of_le hax]
    intro t ht
    have hn : t - 1 ≠ 0 := by linarith [ht.1]
    fun_prop
  have hlog : IntervalIntegrable (fun t : ℝ ↦ 1 / log t) volume a x := by
    simpa only [pow_one] using
      (continuous_log_inv_pow (by linarith : 1 < a) hax 1).intervalIntegrable
  have hg : (∫ t in a..x, g t) =
      (∫ t in a..x, 1 / log t) - ∫ t in a..x, 1 / (t - 1) :=
    intervalIntegral.integral_sub hlog hc.intervalIntegrable
  have hd : ∀ t ∈ Set.uIcc a x, HasDerivAt (fun t ↦ log (t - 1)) (1 / (t - 1)) t := by
    rw [Set.uIcc_of_le hax]
    intro t ht
    have hn : t - 1 ≠ 0 := by linarith [ht.1]
    exact ((hasDerivAt_id t).sub_const 1).log hn
  have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [ButheNumerics.v2.Dev.li_eq (ha.le.trans hax), ButheNumerics.v2.Dev.li_eq ha.le,
    ← intervalIntegral.integral_of_le hx0, ← intervalIntegral.integral_of_le ha0]
  linarith only [hs, hg, hp]

private lemma continuousAt_li {x : ℝ} (hx : 2 < x) : ContinuousAt IEANTN.li x := by
  let a := (2 + x) / 2
  have ha : 2 < a := by dsimp [a]; linarith
  have hax : a < x := by dsimp [a]; linarith
  have hi : IntervalIntegrable (fun t : ℝ ↦ 1 / log t) volume a x := by
    simpa only [pow_one] using
      (continuous_log_inv_pow (by linarith : 1 < a) hax.le 1).intervalIntegrable
  have hm : Measurable (fun t : ℝ ↦ 1 / log t) := by fun_prop
  have h0 : x ≠ 0 := by linarith
  have hlog : log x ≠ 0 := (log_pos (by linarith)).ne'
  have hc : ContinuousAt (fun t : ℝ ↦ 1 / log t) x := by fun_prop
  have h := (intervalIntegral.integral_hasDerivAt_right hi
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hc).continuousAt
  have hf : ContinuousAt (fun y ↦ IEANTN.li a + ∫ t in a..y, 1 / log t) x :=
    continuousAt_const.add h
  refine hf.congr ?_
  filter_upwards [Ioi_mem_nhds hax] with y hy
  change a < y at hy
  linarith only [li_sub_eq_integral ha hy.le]

/-- The paper counts an endpoint prime power with half of its usual weight. -/
noncomputable def midpointPrimeCounting (x : ℝ) : ℝ :=
  IEANTN.riemannPrimeCounting x - (if x = (⌊x⌋₊ : ℝ) then
    (ArithmeticFunction.vonMangoldt ⌊x⌋₊ / log (⌊x⌋₊ : ℝ)) / 2 else 0)

/-- A continuous envelope valid on a left neighborhood bounds the midpoint
count too. This includes a jump at the upper endpoint. -/
theorem midpoint_error_le_of_full {a x : ℝ} {B : ℝ → ℝ}
    (ha : 2 < a) (hax : a < x) (hc : ContinuousAt B x)
    (hbound : ∀ t ∈ Set.Icc a x, |IEANTN.riemannPrimeCounting t - IEANTN.li t| ≤ B t) :
    |midpointPrimeCounting x - IEANTN.li x| ≤ B x := by
  have hboundX := hbound x ⟨hax.le, le_rfl⟩
  by_cases h : x = (⌊x⌋₊ : ℝ)
  · let n := ⌊x⌋₊
    let weight (m : ℕ) := ArithmeticFunction.vonMangoldt m / log (m : ℝ)
    let left := ∑ m ∈ Finset.Ioc 0 (n - 1), weight m
    have hcast : x = (n : ℝ) := h
    have hn : 1 ≤ n := (Nat.one_le_floor_iff x).2 (by linarith)
    have hnadd : ((n - 1 : ℕ) : ℝ) + 1 = x := by
      rw [hcast]
      exact_mod_cast Nat.sub_add_cancel hn
    have hright : IEANTN.riemannPrimeCounting x = left + weight n := by
      rw [riemannPrimeCounting_eq_vonMangoldt_sum (ha.le.trans hax.le)]
      change (∑ m ∈ Finset.Ioc 0 n, weight m) = left + weight n
      have hs : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
        ext m
        simp only [mem_Ioc, mem_insert]
        omega
      rw [hs, sum_insert (by simp only [mem_Ioc]; omega), add_comm]
    have hle : |left - IEANTN.li x| ≤ B x := by
      have hli := continuousAt_li (ha.trans hax)
      refine le_of_tendsto_of_tendsto (b := 𝓝[<] x)
        ((continuousAt_const.sub hli).abs.tendsto.mono_left nhdsWithin_le_nhds)
        (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
      have hstart : max a ((n - 1 : ℕ) : ℝ) < x :=
        max_lt hax (by linarith [hnadd])
      filter_upwards [Ioo_mem_nhdsLT hstart] with y hy
      have hay : a < y := (le_max_left _ _).trans_lt hy.1
      have hf : ⌊y⌋₊ = n - 1 :=
        (Nat.floor_eq_iff (by linarith)).2
          ⟨((le_max_right _ _).trans_lt hy.1).le, by simpa only [hnadd] using hy.2⟩
      have hw : IEANTN.riemannPrimeCounting y = left := by
        rw [riemannPrimeCounting_eq_vonMangoldt_sum (ha.le.trans hay.le), hf]
      change |left - IEANTN.li y| ≤ B y
      rw [← hw]
      exact hbound y ⟨hay.le, hy.2.le⟩
    have hmid : midpointPrimeCounting x - IEANTN.li x =
        ((left - IEANTN.li x) + (IEANTN.riemannPrimeCounting x - IEANTN.li x)) / 2 := by
      rw [midpointPrimeCounting, ite_eq_left h]
      change IEANTN.riemannPrimeCounting x - weight n / 2 - IEANTN.li x = _
      rw [hright]
      ring
    rw [hmid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ht := abs_add_le (left - IEANTN.li x) (IEANTN.riemannPrimeCounting x - IEANTN.li x)
    linarith only [ht, hle, hboundX]
  · simpa [midpointPrimeCounting, h] using hboundX

private lemma li_rebased {a x : ℝ} (ha : 2 < a) (hax : a ≤ x) :
    IEANTN.li x - IEANTN.li a = x / log x - a / log a +
      ∫ t in a..x, 1 / log t ^ 2 := by
  have ha' : 1 < a := by linarith
  have hI₁ : IntervalIntegrable (fun t : ℝ ↦ 1 / log t) volume a x := by
    simpa only [pow_one] using (continuous_log_inv_pow ha' hax 1).intervalIntegrable
  have hI₂ : IntervalIntegrable (fun t : ℝ ↦ 1 / log t ^ 2) volume a x :=
    (continuous_log_inv_pow ha' hax 2).intervalIntegrable
  have hd : ∀ t ∈ Set.uIcc a x, HasDerivAt
      (fun t ↦ t / log t) (1 / log t - 1 / log t ^ 2) t := by
    rw [Set.uIcc_of_le hax]
    intro t ht
    have h0 : t ≠ 0 := by linarith [ht.1]
    have hlog : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    refine ((hasDerivAt_id t).div (hasDerivAt_log h0) hlog).congr_deriv ?_
    simp only [id_eq]
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hI₁.sub hI₂)
  rw [intervalIntegral.integral_sub hI₁ hI₂] at hi
  linarith only [hi, li_sub_eq_integral ha hax]

/-- Exact analytic identity for the IEANTN counting functions, rebased at any a > 2. -/
theorem prime_power_error_identity {a x : ℝ} (ha : 2 < a) (hax : a ≤ x) :
    IEANTN.riemannPrimeCounting x - IEANTN.li x =
      (IEANTN.riemannPrimeCounting a - IEANTN.li a - (Chebyshev.psi a - a) / log a) +
      (Chebyshev.psi x - x) / log x +
      ∫ t in a..x, (Chebyshev.psi t - t) / (t * log t ^ 2) := by
  have ha' : 1 < a := by linarith
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hi := intervalIntegral.integral_interval_sub_left
    (psi_kernel_integrable h2 (ha.le.trans hax)) (psi_kernel_integrable h2 ha.le)
  have hlogInt : IntervalIntegrable (fun t : ℝ ↦ 1 / log t ^ 2) volume a x :=
    (continuous_log_inv_pow ha' hax 2).intervalIntegrable
  have hdiff :
      (∫ t in a..x, (Chebyshev.psi t - t) / (t * log t ^ 2)) =
        (∫ t in a..x, Chebyshev.psi t / (t * log t ^ 2)) - ∫ t in a..x, 1 / log t ^ 2 := by
    rw [← intervalIntegral.integral_sub (psi_kernel_integrable ha' hax) hlogInt]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hax] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl : log t ≠ 0 := (log_pos (ha'.trans_le ht.1)).ne'
    field_simp
  rw [hdiff, sub_div, sub_div]
  linarith [j_from_two (ha.le.trans hax), j_from_two ha.le, li_rebased ha hax]

/-- Bounding the psi error by a multiple of `sqrt t * log t ^ 2` turns
the integral in the transfer formula into a difference of square roots. -/
theorem psi_error_integral_bound {a x K : ℝ} (ha : 1 < a) (hax : a ≤ x)
    (hpsi : ∀ t ∈ Set.Icc a x, |Chebyshev.psi t - t| ≤ K * sqrt t * log t ^ 2) :
    |∫ t in a..x, (Chebyshev.psi t - t) / (t * log t ^ 2)| ≤
      2 * K * (sqrt x - sqrt a) := by
  let f := fun t : ℝ ↦ (Chebyshev.psi t - t) / (t * log t ^ 2)
  have hcont : ContinuousOn (fun t : ℝ ↦ K / sqrt t) (Set.uIcc a x) := by
    rw [Set.uIcc_of_le hax]
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hs : sqrt t ≠ 0 := (sqrt_pos.2 ht0).ne'
    fun_prop
  have hmajor (t : ℝ) (ht : t ∈ Set.Icc a x) : |f t| ≤ K / sqrt t := by
    have ht0 : 0 < t := by linarith [ht.1]
    have hs : 0 < sqrt t := sqrt_pos.2 ht0
    have hl : 0 < log t := log_pos (ha.trans_le ht.1)
    have hden : 0 < t * log t ^ 2 := by positivity
    have hratio : sqrt t / t = 1 / sqrt t := by
      rw [div_eq_div_iff ht0.ne' hs.ne']
      simpa [pow_two] using sq_sqrt ht0.le
    dsimp [f]
    rw [abs_div, abs_of_pos hden]
    calc
      _ ≤ (K * sqrt t * log t ^ 2) / (t * log t ^ 2) :=
        div_le_div_of_nonneg_right (hpsi t ht) hden.le
      _ = K * (sqrt t / t) := by field_simp
      _ = _ := by rw [hratio]; ring
  have hd : ∀ t ∈ Set.uIcc a x, HasDerivAt (fun t ↦ (2 * K) * sqrt t) (K / sqrt t) t := by
    rw [Set.uIcc_of_le hax]
    intro t ht
    have h0 : 0 < t := by linarith [ht.1]
    have hs : sqrt t ≠ 0 := (sqrt_pos.2 h0).ne'
    refine ((hasDerivAt_sqrt h0.ne').const_mul (2 * K)).congr_deriv ?_
    field_simp
  calc
    _ ≤ ∫ t in a..x, |f t| := intervalIntegral.abs_integral_le_integral_abs hax
    _ ≤ ∫ t in a..x, K / sqrt t := intervalIntegral.integral_mono_on hax
      (psi_error_kernel_integrable ha hax).abs hcont.intervalIntegrable hmajor
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
      ring

/-- Transfer a psi bound with a logarithmic saving. The endpoint keeps that
saving and the integral costs at most `2 * K * (sqrt x - sqrt a)`. -/
theorem prime_power_error_bound_with_saving {a x K d : ℝ} (ha : 2 < a) (hax : a ≤ x)
    (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hpsi : ∀ t ∈ Set.Icc a x, |Chebyshev.psi t - t| ≤ K * sqrt t * log t * (log t - d)) :
    |IEANTN.riemannPrimeCounting x - IEANTN.li x| ≤
      |IEANTN.riemannPrimeCounting a - IEANTN.li a - (Chebyshev.psi a - a) / log a| +
      K * sqrt x * (log x - d) + 2 * K * (sqrt x - sqrt a) := by
  have ha' : 1 < a := by linarith
  let f := fun t : ℝ ↦ (Chebyshev.psi t - t) / (t * log t ^ 2)
  have hi : |∫ t in a..x, f t| ≤ 2 * K * (sqrt x - sqrt a) := by
    apply psi_error_integral_bound ha' hax
    intro t ht
    have hl : 0 < log t := log_pos (ha'.trans_le ht.1)
    refine (hpsi t ht).trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hd) (by positivity)
  have hlx : 0 < log x := log_pos (ha'.trans_le hax)
  have hend : |(Chebyshev.psi x - x) / log x| ≤ K * sqrt x * (log x - d) := by
    rw [abs_div, abs_of_pos hlx, div_le_iff₀ hlx]
    rw [mul_right_comm (K * sqrt x)]
    exact hpsi x ⟨hax, le_rfl⟩
  rw [prime_power_error_identity ha hax]
  calc
    _ ≤ |IEANTN.riemannPrimeCounting a - IEANTN.li a - (Chebyshev.psi a - a) / log a| +
        |(Chebyshev.psi x - x) / log x| + |∫ t in a..x, f t| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add le_rfl hend) hi

/-- The transfer with no saving in the input psi bound. -/
theorem prime_power_error_bound {a x K : ℝ} (ha : 2 < a) (hax : a ≤ x) (hK : 0 ≤ K)
    (hpsi : ∀ t ∈ Set.Icc a x, |Chebyshev.psi t - t| ≤ K * sqrt t * log t ^ 2) :
    |IEANTN.riemannPrimeCounting x - IEANTN.li x| ≤
      |IEANTN.riemannPrimeCounting a - IEANTN.li a - (Chebyshev.psi a - a) / log a| +
      K * sqrt x * log x + 2 * K * (sqrt x - sqrt a) := by
  simpa only [sub_zero] using prime_power_error_bound_with_saving (d := 0) ha hax hK le_rfl
    (fun t ht ↦ by simpa [pow_two, mul_assoc] using hpsi t ht)

end ButheTail
