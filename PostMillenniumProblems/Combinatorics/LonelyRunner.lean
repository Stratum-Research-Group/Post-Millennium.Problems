/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-!
# Lonely Runner Conjecture (Problem 10)

Formalizes `LonelyRunnerConjecture` with `k ≥ 1` moving runners (non-zero, distinct
integer speeds) and a stationary observer at `0`: there exists a single time `t : ℝ`
such that every moving runner is at circle distance at least `1 / (k + 1)` from `0`.
Proves (`sorry`-free):
1. `lonelyRunner_one`: the `k = 1` moving runner (2 total runners) case.
-/

namespace PostMillenniumProblems.Combinatorics

/-- **Lonely Runner Conjecture:** for `k ≥ 1` moving runners with distinct non-zero
integer speeds (and a stationary observer at `0`), there exists a single time `t` at which
every moving runner is at circle distance at least `1 / (k + 1)` from `0`. -/
def LonelyRunnerConjecture : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (v : Fin k → ℤ),
    (∀ i : Fin k, v i ≠ 0) → Function.Injective v →
    ∃ t : ℝ, ∀ i : Fin k, ∀ n : ℤ,
      (1 : ℝ) / (k + 1) ≤ |t * (v i : ℝ) - (n : ℝ)|

/-- The `k = 1` moving runner (2 total runners) case of the Lonely Runner Conjecture. -/
theorem lonelyRunner_one (v : Fin 1 → ℤ) (hv0 : ∀ i : Fin 1, v i ≠ 0) :
    ∃ t : ℝ, ∀ i : Fin 1, ∀ n : ℤ,
      (1 : ℝ) / ((1 : ℕ) + 1) ≤ |t * (v i : ℝ) - (n : ℝ)| := by
  refine ⟨1 / (2 * (v 0 : ℝ)), fun i n => ?_⟩
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  have hne : (v 0 : ℝ) ≠ 0 := by exact_mod_cast hv0 0
  have hmul : 1 / (2 * (v 0 : ℝ)) * (v 0 : ℝ) = 1 / 2 := by field_simp
  rw [hmul]
  norm_num
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma dist_ge_third_of_mem_Icc {x : ℝ} (h1 : 1 / 3 ≤ x) (h2 : x ≤ 2 / 3) (n : ℤ) :
    (1 : ℝ) / 3 ≤ |x - (n : ℝ)| := by
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma exists_dist_ge_third_in_interval {L R : ℝ} (hLR : 2 / 3 ≤ R - L) :
    ∃ x : ℝ, L ≤ x ∧ x ≤ R ∧ ∀ n : ℤ, (1 : ℝ) / 3 ≤ |x - (n : ℝ)| := by
  by_cases hL : ∀ n : ℤ, (1 : ℝ) / 3 ≤ |L - (n : ℝ)|
  · exact ⟨L, le_rfl, by linarith, hL⟩
  · push_neg at hL
    obtain ⟨m, hm⟩ := hL
    have hm1 : (m : ℝ) - 1 / 3 < L := by
      rcases abs_lt.mp hm with ⟨h1, _⟩; linarith
    have hm2 : L < (m : ℝ) + 1 / 3 := by
      rcases abs_lt.mp hm with ⟨_, h2⟩; linarith
    refine ⟨(m : ℝ) + 1 / 3, by linarith, by linarith, fun n => ?_⟩
    have h_eq : (m : ℝ) + 1 / 3 - (n : ℝ) = ((m - n : ℤ) : ℝ) + 1 / 3 := by
      push_cast; ring
    rw [h_eq]
    rcases le_or_gt (m - n) 0 with hmn | hmn
    · rcases eq_or_lt_of_le hmn with h0 | hlt
      · rw [h0]; simp
      · have : ((m - n : ℤ) : ℝ) ≤ -1 := by
          have : m - n ≤ -1 := by omega
          exact_mod_cast this
        rw [abs_of_nonpos (by linarith)]; linarith
    · have : (1 : ℝ) ≤ ((m - n : ℤ) : ℝ) := by exact_mod_cast hmn
      rw [abs_of_nonneg (by linarith)]; linarith

/-- The `k = 2` moving runners (3 total runners) case of the Lonely Runner Conjecture. -/
theorem lonelyRunner_two (v : Fin 2 → ℤ) (hv0 : ∀ i : Fin 2, v i ≠ 0) :
    ∃ t : ℝ, ∀ i : Fin 2, ∀ n : ℤ,
      (1 : ℝ) / ((2 : ℕ) + 1) ≤ |t * (v i : ℝ) - (n : ℝ)| := by
  have h_abs_sign : ∀ (t x : ℝ) (n : ℤ),
      |t * (-x) - (n : ℝ)| = |t * x - ((-n : ℤ) : ℝ)| := by
    intro t x n
    have h1 : t * (-x) - (n : ℝ) = -(t * x - ((-n : ℤ) : ℝ)) := by
      push_cast; ring
    rw [h1, abs_neg]
  have h_two_pos : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
      ∃ t : ℝ, (∀ n : ℤ, (1 : ℝ) / 3 ≤ |t * (a : ℝ) - (n : ℝ)|) ∧
               (∀ n : ℤ, (1 : ℝ) / 3 ≤ |t * (b : ℝ) - (n : ℝ)|) := by
    intro a b ha hb
    wlog hab : b ≤ a generalizing a b
    · obtain ⟨t, ht1, ht2⟩ := this b a hb ha (by omega)
      exact ⟨t, ht2, ht1⟩
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have habR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
    by_cases h2b : a ≤ 2 * b
    · have h2bR : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast h2b
      refine ⟨1 / ((a : ℝ) + (b : ℝ)), fun n => ?_, fun n => ?_⟩
      · apply dist_ge_third_of_mem_Icc
        · rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
        · rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
      · apply dist_ge_third_of_mem_Icc
        · rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
        · rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
    · have h2bR : 2 * (b : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 2 * b < a)
      have hLR : 2 / 3 ≤ (2 * (a : ℝ)) / (3 * (b : ℝ)) - (a : ℝ) / (3 * (b : ℝ)) := by
        have : (2 * (a : ℝ)) / (3 * (b : ℝ)) - (a : ℝ) / (3 * (b : ℝ)) = (a : ℝ) / (3 * (b : ℝ)) := by ring
        rw [this, le_div_iff₀ (by linarith)]
        linarith
      obtain ⟨x, hxL, hxR, hx⟩ := exists_dist_ge_third_in_interval hLR
      refine ⟨x / (a : ℝ), fun n => ?_, fun n => ?_⟩
      · have hmul : (x / (a : ℝ)) * (a : ℝ) = x := by field_simp
        rw [hmul]; exact hx n
      · apply dist_ge_third_of_mem_Icc
        · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          have : (a : ℝ) / (3 * (b : ℝ)) ≤ x := hxL
          rw [div_le_iff₀ (by linarith)] at this
          linarith
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          have : x ≤ 2 * (a : ℝ) / (3 * (b : ℝ)) := hxR
          rw [le_div_iff₀ (by linarith)] at this
          linarith
  obtain ⟨t, ht0, ht1⟩ := h_two_pos (v 0).natAbs (v 1).natAbs
    (Int.natAbs_pos.mpr (hv0 0)) (Int.natAbs_pos.mpr (hv0 1))
  refine ⟨t, fun i n => ?_⟩
  norm_num
  match i with
  | ⟨0, _⟩ =>
    change (1 : ℝ) / 3 ≤ |t * (v 0 : ℝ) - (n : ℝ)|
    rcases Int.natAbs_eq (v 0) with h | h
    · have h' : (v 0 : ℝ) = ((v 0).natAbs : ℝ) := by exact_mod_cast h
      rw [h']; exact ht0 n
    · have h' : (v 0 : ℝ) = -((v 0).natAbs : ℝ) := by exact_mod_cast h
      rw [h', h_abs_sign]; exact ht0 (-n)
  | ⟨1, _⟩ =>
    change (1 : ℝ) / 3 ≤ |t * (v 1 : ℝ) - (n : ℝ)|
    rcases Int.natAbs_eq (v 1) with h | h
    · have h' : (v 1 : ℝ) = ((v 1).natAbs : ℝ) := by exact_mod_cast h
      rw [h']; exact ht1 n
    · have h' : (v 1 : ℝ) = -((v 1).natAbs : ℝ) := by exact_mod_cast h
      rw [h', h_abs_sign]; exact ht1 (-n)

end PostMillenniumProblems.Combinatorics
