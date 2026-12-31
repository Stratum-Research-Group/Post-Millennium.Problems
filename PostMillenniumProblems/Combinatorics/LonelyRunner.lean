/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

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

end PostMillenniumProblems.Combinatorics
