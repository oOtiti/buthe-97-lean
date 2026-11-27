/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import Primes
import SharpData
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases

/-!
The finite version of Büthe's half-weight count on `x ≤ 5000`. At a prime power the
paper averages the left and right counts. The upper bound `2^13 > 5000` makes the
finite enumeration complete.
-/

open Set
namespace ButheSharp

set_option Elab.async false

def powerValue (p : ℕ × ℕ) : ℕ := p.1 ^ (p.2 + 1)

private def primeBases : List ℕ := (List.range 5001).filter ButheNumerics.v2.Dev.isPrime

private def enumeratePrimePowers : List (ℕ × ℕ) :=
  (primeBases ×ˢ List.range 12).filter (fun p ↦ decide (powerValue p ≤ 5000))

def primePowers : List (ℕ × ℕ) := Data.primePowers

-- Normalize the finite enumeration once so endpoint checks can share its value.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem primePowers_eq : primePowers = enumeratePrimePowers := by
  decide +kernel

theorem mem_primePowers {p : ℕ × ℕ} :
    p ∈ primePowers ↔ p.1.Prime ∧ powerValue p ≤ 5000 := by
  rcases p with ⟨p, k⟩
  simp only [primePowers_eq, enumeratePrimePowers, primeBases, List.mem_filter, List.mem_product, List.mem_range,
    ButheNumerics.v2.Dev.isPrime_iff, powerValue]
  constructor
  · exact fun h ↦ ⟨h.1.1.2, of_decide_eq_true h.2⟩
  · rintro ⟨hp, hmax⟩
    have hp₂ := hp.two_le
    have hp_le : p ≤ p ^ (k + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by omega) (one_le_pow₀ (by omega))
    have hk : k < 12 := by
      by_contra! h
      have hbig : 8192 ≤ p ^ (k + 1) := calc
        8192 = (2 : ℕ) ^ 13 := by decide
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by decide) (by omega)
        _ ≤ p ^ (k + 1) := pow_le_pow_left₀ (by decide) hp₂ _
      omega
    exact ⟨⟨⟨by omega, hp⟩, hk⟩, decide_eq_true hmax⟩

theorem primePowers_nodup : primePowers.Nodup := by
  rw [primePowers_eq]
  unfold enumeratePrimePowers primeBases
  exact ((List.nodup_range.filter _).product List.nodup_range).filter _

private def weight (p : ℕ × ℕ) : ℚ := 1 / ((p.2 + 1 : ℕ) : ℚ)

-- All exponents are at most 12. Sum integer multiples of 1/27720 before dividing.
private def weightUnits (p : ℕ × ℕ) : ℕ := 27720 / (p.2 + 1)

private theorem units_sound {k : ℕ} (hk : k < 12) :
    ((27720 / (k + 1) : ℕ) : ℚ) / 27720 = 1 / ((k + 1 : ℕ) : ℚ) := by
  interval_cases k <;> norm_num

private theorem power_exponent_lt {p : ℕ × ℕ} (hp : p ∈ primePowers) : p.2 < 12 := by
  rw [primePowers_eq] at hp
  rcases p with ⟨p, k⟩
  exact List.mem_range.mp (List.mem_product.mp (List.mem_filter.mp hp).1).2

private def countUnits (test : ℕ × ℕ → Bool) : ℚ :=
  ((primePowers.map fun p ↦ if test p then weightUnits p else 0).sum : ℚ) / 27720

private theorem countUnits_eq (test : ℕ × ℕ → Bool) :
    countUnits test = (primePowers.map fun p ↦ if test p then weight p else 0).sum := by
  have sum_eq (powers : List (ℕ × ℕ)) (h : ∀ p ∈ powers, p.2 < 12) :
      ((powers.map fun p ↦ if test p then weightUnits p else 0).sum : ℚ) / 27720 =
        (powers.map fun p ↦ if test p then weight p else 0).sum := by
    induction powers with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      rw [ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]
      by_cases hp : test p = true
      · simp only [hp, ite_true]
        rw [weight, weightUnits, units_sound (h p (by simp))]
      · simp [hp]
  exact sum_eq primePowers fun _ hp ↦ power_exponent_lt hp

/-- The count immediately to the right of a natural endpoint. -/
def rightCount (n : ℕ) : ℚ := countUnits (fun p ↦ decide (powerValue p ≤ n))

def leftCount (n : ℕ) : ℚ := countUnits (fun p ↦ decide (powerValue p < n))

private theorem rightCount_eq (n : ℕ) :
    rightCount n = (primePowers.map fun p ↦ if powerValue p ≤ n then weight p else 0).sum := by
  rw [rightCount, countUnits_eq]
  simp

private theorem leftCount_eq (n : ℕ) :
    leftCount n = (primePowers.map fun p ↦ if powerValue p < n then weight p else 0).sum := by
  rw [leftCount, countUnits_eq]
  simp

def pointCount (n : ℕ) : ℚ := (leftCount n + rightCount n) / 2

theorem pointCount_between (n : ℕ) : leftCount n ≤ pointCount n ∧ pointCount n ≤ rightCount n := by
  have h : leftCount n ≤ rightCount n := by
    rw [leftCount_eq, rightCount_eq]
    generalize primePowers = powers
    induction powers with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      apply add_le_add _ ih
      by_cases hp : powerValue p < n
      · simp [hp, hp.le]
      · simp only [ite_eq_right hp]
        split
        · exact div_nonneg (by norm_num) (by positivity)
        · rfl
  unfold pointCount
  constructor <;> linarith

/-- Büthe's count: prime powers below `x` carry weight `1/k`, and those at `x`
carry weight `1/(2k)`. On the domain of the theorem all contributing powers are enumerated. -/
noncomputable def paperCount (x : ℝ) : ℝ :=
  ((primePowers.map fun p ↦ if (powerValue p : ℝ) < x then (weight p : ℝ) else 0).sum +
   (primePowers.map fun p ↦ if (powerValue p : ℝ) ≤ x then (weight p : ℝ) else 0).sum) / 2

theorem paperCount_eq_weighted_sum (x : ℝ) :
    paperCount x = (primePowers.map fun p ↦
      if (powerValue p : ℝ) < x then 1 / ((p.2 + 1 : ℕ) : ℝ)
      else if (powerValue p : ℝ) = x then 1 / (2 * ((p.2 + 1 : ℕ) : ℝ)) else 0).sum := by
  unfold paperCount
  generalize primePowers = powers
  induction powers with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    simp only [weight, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at ih
    rcases lt_trichotomy (powerValue p : ℝ) x with h | h | h
    · simp only [h, h.le, ite_true, weight, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      linarith
    · simp only [h, lt_self_iff_false, le_refl, ite_true, ite_false, weight, Rat.cast_div,
        Rat.cast_one, Rat.cast_natCast]
      rw [mul_comm (2 : ℝ), ← div_div]
      linarith
    · simp only [not_lt_of_ge h.le, h.ne', not_le_of_gt h, ite_false, zero_add, weight,
        Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      exact ih

theorem paperCount_nat (n : ℕ) : paperCount n = (pointCount n : ℝ) := by
  simp [paperCount, pointCount, leftCount_eq, rightCount_eq, Rat.cast_list_sum, List.map_map,
    Function.comp_def, apply_ite]

private def interiorEnds : List ℕ :=
  (primePowers.map powerValue).filter fun n ↦ decide (59 < n ∧ n < 5000)

private def sortedInterior : List ℕ := interiorEnds.insertionSort (· ≤ ·)

def rightEnds : List ℕ := Data.rightEnds
def endpoints : List ℕ := 59 :: rightEnds

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rightEnds_eq : rightEnds = sortedInterior ++ [5000] := by
  decide +kernel

private def gapsFrom (a : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | b :: rest => (a, b) :: gapsFrom b rest

def gaps : List (ℕ × ℕ) := gapsFrom 59 rightEnds

-- Leave the enumeration folded while elaborating the structural proofs.
attribute [local irreducible] rightEnds endpoints gaps

private theorem gap_endpoints {rest : List ℕ} {start a b : ℕ}
    (h : (a, b) ∈ gapsFrom start rest) : a ∈ start :: rest ∧ b ∈ rest := by
  induction rest generalizing start with
  | nil => simp [gapsFrom] at h
  | cons c cs ih =>
    simp only [gapsFrom, List.mem_cons] at h
    rcases h with h | h
    · cases h; simp
    · obtain ⟨ha, hb⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

theorem gap_mem_endpoints {a b : ℕ} (hab : (a, b) ∈ gaps) :
    a ∈ endpoints ∧ b ∈ endpoints := by
  unfold gaps at hab
  unfold endpoints
  exact ⟨(gap_endpoints hab).1, List.mem_cons_of_mem _ (gap_endpoints hab).2⟩

private theorem no_end_inside_gap {rest : List ℕ} {start a b n : ℕ}
    (hs : (start :: rest).Pairwise (· ≤ ·)) (hg : (a, b) ∈ gapsFrom start rest)
    (hn : n ∈ start :: rest) : ¬ (a < n ∧ n < b) := by
  induction rest generalizing start with
  | nil => simp [gapsFrom] at hg
  | cons c cs ih =>
    have hs' := List.pairwise_cons.mp hs
    simp only [gapsFrom, List.mem_cons] at hg hn
    rcases hg with h | h
    · cases h
      rcases hn with rfl | rfl | hn
      · omega
      · omega
      · have := (List.pairwise_cons.mp hs'.2).1 n hn
        omega
    · rcases hn with rfl | hn
      · have ha := (gap_endpoints h).1
        have := hs'.1 a ha
        omega
      · exact ih hs'.2 h (List.mem_cons.mpr hn)

private theorem sorted_endpoints : endpoints.Pairwise (· ≤ ·) := by
  have hi : ∀ n ∈ sortedInterior, 59 < n ∧ n < 5000 := by
    intro n hn
    have h : n ∈ interiorEnds := (List.mem_insertionSort (· ≤ ·)).mp hn
    exact of_decide_eq_true (List.mem_filter.mp h).2
  unfold endpoints
  rw [rightEnds_eq]
  rw [List.pairwise_cons, List.pairwise_append]
  refine ⟨?_, List.pairwise_insertionSort (· ≤ ·) interiorEnds, by simp, ?_⟩
  · intro n hn
    simp only [List.mem_append, List.mem_singleton] at hn
    rcases hn with h | rfl
    · exact (hi n h).1.le
    · decide
  · intro n hn m hm
    simp only [List.mem_singleton] at hm
    subst m
    exact (hi n hn).2.le

theorem gap_has_no_power {a b : ℕ} (hab : (a, b) ∈ gaps) {p : ℕ × ℕ}
    (hp : p ∈ primePowers) (ha : 59 ≤ a) (hb : b ≤ 5000) :
    ¬ (a < powerValue p ∧ powerValue p < b) := by
  intro hp'
  have hmem : powerValue p ∈ sortedInterior := by
    apply (List.mem_insertionSort (· ≤ ·)).mpr
    unfold interiorEnds
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem hp, decide_eq_true
      ⟨ha.trans_lt hp'.1, hp'.2.trans_le hb⟩⟩
  have hn : powerValue p ∈ endpoints := by
    unfold endpoints
    rw [rightEnds_eq]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hmem)
  unfold endpoints at hn
  unfold gaps at hab
  have hs := sorted_endpoints
  unfold endpoints at hs
  exact no_end_inside_gap hs hab hn hp'

theorem gap_counts_agree {a b : ℕ} (hab : (a, b) ∈ gaps) (ha : 59 ≤ a) (hb : b ≤ 5000)
    (hlt : a < b) : rightCount a = leftCount b := by
  rw [rightCount_eq, leftCount_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have heq : powerValue p ≤ a ↔ powerValue p < b := by
    constructor
    · exact fun h ↦ h.trans_lt hlt
    · intro h
      by_contra! hn
      exact gap_has_no_power hab hp ha hb ⟨hn, h⟩
  simp only [heq]

theorem paperCount_in_gap {a b : ℕ} (hab : (a, b) ∈ gaps) (ha : 59 ≤ a) (hb : b ≤ 5000)
    {x : ℝ} (hx : x ∈ Ioo (a : ℝ) b) : paperCount x = (rightCount a : ℝ) := by
  have hsum (lt : Bool) :
      (primePowers.map fun p ↦
        if (if lt then (powerValue p : ℝ) < x else (powerValue p : ℝ) ≤ x)
        then (weight p : ℝ) else 0).sum = (rightCount a : ℝ) := by
    simp only [rightCount_eq, Rat.cast_list_sum, List.map_map, Function.comp_def, apply_ite, Rat.cast_zero]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    by_cases hpa : powerValue p ≤ a
    · have hl : (powerValue p : ℝ) < x := (by exact_mod_cast hpa : (powerValue p : ℝ) ≤ a).trans_lt hx.1
      cases lt <;> simp [hpa, hl, hl.le]
    · have hpb : b ≤ powerValue p := by
        by_contra h
        exact (gap_has_no_power (a := a) (b := b) (p := p) hab hp ha hb)
          ⟨Nat.lt_of_not_ge hpa, Nat.lt_of_not_ge h⟩
      have hl : x < (powerValue p : ℝ) := hx.2.trans_le (by exact_mod_cast hpb)
      cases lt <;> simp [hpa, not_lt_of_ge hl.le, not_le_of_gt hl]
  have hleft : (primePowers.map fun p ↦ if (powerValue p : ℝ) < x then (weight p : ℝ)
      else 0).sum = (rightCount a : ℝ) := by simpa using hsum true
  have hright : (primePowers.map fun p ↦ if (powerValue p : ℝ) ≤ x then (weight p : ℝ)
      else 0).sum = (rightCount a : ℝ) := by simpa using hsum false
  rw [paperCount, hleft, hright]
  ring

private theorem gap_or_endpoint {x : ℝ} (start : ℕ) (rest : List ℕ) (hx : (start : ℝ) < x)
    (hr : ∃ n ∈ rest, x ≤ (n : ℝ)) :
    (∃ n ∈ rest, x = (n : ℝ)) ∨
      ∃ a b : ℕ, (a, b) ∈ gapsFrom start rest ∧ x ∈ Ioo (a : ℝ) b := by
  induction rest generalizing start with
  | nil => simp at hr
  | cons b bs ih =>
    rcases lt_trichotomy x (b : ℝ) with h | h | h
    · exact Or.inr ⟨start, b, by simp [gapsFrom], hx, h⟩
    · exact Or.inl ⟨b, by simp, h⟩
    · have hr' : ∃ n ∈ bs, x ≤ (n : ℝ) := by
        obtain ⟨n, hn, hxn⟩ := hr
        rcases List.mem_cons.mp hn with rfl | hn
        · exact (not_le_of_gt h hxn).elim
        · exact ⟨n, hn, hxn⟩
      rcases ih b h hr' with ⟨n, hn, he⟩ | ⟨a, c, hg, he⟩
      · exact Or.inl ⟨n, List.mem_cons_of_mem _ hn, he⟩
      · exact Or.inr ⟨a, c, List.mem_cons_of_mem _ hg, he⟩

theorem locate {x : ℝ} (hx : x ∈ Set.Ioc (59 : ℝ) 5000) :
    (∃ n ∈ endpoints, x = (n : ℝ)) ∨ ∃ a b : ℕ, (a, b) ∈ gaps ∧ x ∈ Ioo (a : ℝ) b := by
  have h := gap_or_endpoint 59 rightEnds hx.1 ⟨5000, by simp [rightEnds_eq], hx.2⟩
  unfold endpoints gaps
  exact h.imp (fun ⟨n, hn, he⟩ ↦ ⟨n, List.mem_cons_of_mem _ hn, he⟩) id

end ButheSharp
