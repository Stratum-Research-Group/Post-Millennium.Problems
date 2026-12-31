/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lonely Runner Conjecture (Problem 10)

Formalizes `LonelyRunnerConjecture` (via distance to the nearest integer `|x - n| ≥ 1 / k`
for all `n : ℤ`) and proves (`sorry`-free):
1. `lonelyRunner_two`: the `k = 2` case of the Lonely Runner Conjecture.
-/

namespace PostMillenniumProblems.Combinatorics

/-- **Lonely Runner Conjecture:** for `k ≥ 2` runners with distinct integer speeds,
every runner `i` is at some time `t` at circle distance at least `1 / k` from all others. -/
def LonelyRunnerConjecture : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (v : Fin k → ℤ), Function.Injective v → ∀ i : Fin k,
    ∃ t : ℝ, ∀ j : Fin k, j ≠ i → ∀ n : ℤ,
      (1 : ℝ) / k ≤ |t * ((v i : ℝ) - v j) - (n : ℝ)|

/-- The `k = 2` case of the Lonely Runner Conjecture. -/
theorem lonelyRunner_two (v : Fin 2 → ℤ) (hv : Function.Injective v) (i : Fin 2) :
    ∃ t : ℝ, ∀ j : Fin 2, j ≠ i → ∀ n : ℤ,
      (1 : ℝ) / 2 ≤ |t * ((v i : ℝ) - v j) - (n : ℝ)| := by
  have half_dist : ∀ n : ℤ, (1 : ℝ) / 2 ≤ |(1 : ℝ) / 2 - (n : ℝ)| := by
    intro n
    rcases le_or_gt n 0 with hn | hn
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [abs_of_nonpos (by linarith)]
      linarith
  match i with
  | ⟨0, _⟩ =>
    refine ⟨1 / (2 * ((v 0 : ℝ) - v 1)), fun j hj n => ?_⟩
    match j with
    | ⟨0, _⟩ => exact absurd rfl hj
    | ⟨1, _⟩ =>
      change (1 : ℝ) / 2 ≤ |1 / (2 * ((v 0 : ℝ) - v 1)) * ((v 0 : ℝ) - v 1) - (n : ℝ)|
      have hne : (v 0 : ℝ) - v 1 ≠ 0 := by
        intro h
        have h' : (v 0 : ℝ) = (v 1 : ℝ) := sub_eq_zero.mp h
        have : v 0 = v 1 := by exact_mod_cast h'
        exact absurd (hv this) (by decide)
      have hmul : 1 / (2 * ((v 0 : ℝ) - v 1)) * ((v 0 : ℝ) - v 1) = 1 / 2 := by
        field_simp
      rw [hmul]
      exact half_dist n
  | ⟨1, _⟩ =>
    refine ⟨1 / (2 * ((v 1 : ℝ) - v 0)), fun j hj n => ?_⟩
    match j with
    | ⟨0, _⟩ =>
      change (1 : ℝ) / 2 ≤ |1 / (2 * ((v 1 : ℝ) - v 0)) * ((v 1 : ℝ) - v 0) - (n : ℝ)|
      have hne : (v 1 : ℝ) - v 0 ≠ 0 := by
        intro h
        have h' : (v 1 : ℝ) = (v 0 : ℝ) := sub_eq_zero.mp h
        have : v 1 = v 0 := by exact_mod_cast h'
        exact absurd (hv this) (by decide)
      have hmul : 1 / (2 * ((v 1 : ℝ) - v 0)) * ((v 1 : ℝ) - v 0) = 1 / 2 := by
        field_simp
      rw [hmul]
      exact half_dist n
    | ⟨1, _⟩ => exact absurd rfl hj

end PostMillenniumProblems.Combinatorics
