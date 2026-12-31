/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Hadwiger-Nelson Problem (Problem 13)

Formalizes the unit-distance graph on `ℝ × ℝ`, `IsUnitDistColoring`,
`HadwigerNelsonChromaticNumber`, and proves (`sorry`-free):
1. `not_two_colorable`: `ℝ²` cannot be 2-colored without a monochromatic unit-distance pair
   (witnessed by the equilateral triangle `(0, 0)`, `(1, 0)`, `(1/2, √3 / 2)`).
-/

namespace PostMillenniumProblems.Combinatorics

/-- Two points in `ℝ × ℝ` are at Euclidean distance `1`. -/
def unitDist (p q : ℝ × ℝ) : Prop :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1

/-- A `k`-coloring of `ℝ × ℝ` with no monochromatic unit-distance pair. -/
def IsUnitDistColoring (k : ℕ) (c : ℝ × ℝ → Fin k) : Prop :=
  ∀ p q : ℝ × ℝ, unitDist p q → c p ≠ c q

/-- `k` is the chromatic number of the unit-distance graph of `ℝ²`. -/
def HadwigerNelsonChromaticNumber (k : ℕ) : Prop :=
  (∃ c : ℝ × ℝ → Fin k, IsUnitDistColoring k c) ∧
  (∀ m < k, ¬ ∃ c : ℝ × ℝ → Fin m, IsUnitDistColoring m c)

/-- **Lower bound `χ(ℝ², 1) ≥ 3`:** the unit-distance graph of `ℝ²` is not 2-colorable,
witnessed by the unit equilateral triangle `(0, 0)`, `(1, 0)`, `(1/2, √3 / 2)`. -/
theorem not_two_colorable :
    ¬ ∃ c : ℝ × ℝ → Fin 2, IsUnitDistColoring 2 c := by
  rintro ⟨c, hc⟩
  let p₁ : ℝ × ℝ := (0, 0)
  let p₂ : ℝ × ℝ := (1, 0)
  let p₃ : ℝ × ℝ := (1 / 2, Real.sqrt 3 / 2)
  have h12 : unitDist p₁ p₂ := by unfold unitDist; norm_num
  have h13 : unitDist p₁ p₃ := by
    unfold unitDist
    simp only [p₁, p₃]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h23 : unitDist p₂ p₃ := by
    unfold unitDist
    simp only [p₂, p₃]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hc12 : c p₁ ≠ c p₂ := hc p₁ p₂ h12
  have hc13 : c p₁ ≠ c p₃ := hc p₁ p₃ h13
  have hc23 : c p₂ ≠ c p₃ := hc p₂ p₃ h23
  omega

end PostMillenniumProblems.Combinatorics
