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

/-- **Lower bound `χ(ℝ², 1) ≥ 4` (Moser spindle):** the unit-distance graph of `ℝ²` is not
3-colorable, witnessed by the 7-vertex, 11-edge Moser spindle. -/
theorem not_three_colorable :
    ¬ ∃ c : ℝ × ℝ → Fin 3, IsUnitDistColoring 3 c := by
  rintro ⟨c, hc⟩
  let cosT : ℝ := 5 / 6
  let sinT : ℝ := Real.sqrt 11 / 6
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : cosT ^ 2 + sinT ^ 2 = 1 := by
    simp only [cosT, sinT]; nlinarith
  let rot : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 * cosT - p.2 * sinT, p.1 * sinT + p.2 * cosT)
  have hrot_dist : ∀ p q : ℝ × ℝ, unitDist p q → unitDist (rot p) (rot q) := by
    intro p q hpq
    unfold unitDist at hpq ⊢
    simp only [rot]
    nlinarith
  let p0 : ℝ × ℝ := (0, 0)
  let p1 : ℝ × ℝ := (1, 0)
  let p2 : ℝ × ℝ := (1 / 2, Real.sqrt 3 / 2)
  let p3 : ℝ × ℝ := (3 / 2, Real.sqrt 3 / 2)
  have hp01 : unitDist p0 p1 := by unfold unitDist; norm_num
  have hp02 : unitDist p0 p2 := by unfold unitDist; simp only [p0, p2]; nlinarith
  have hp12 : unitDist p1 p2 := by unfold unitDist; simp only [p1, p2]; nlinarith
  have hp13 : unitDist p1 p3 := by unfold unitDist; simp only [p1, p3]; nlinarith
  have hp23 : unitDist p2 p3 := by unfold unitDist; simp only [p2, p3]; norm_num
  have hq01 : unitDist p0 (rot p1) := by
    have : rot p0 = p0 := by simp [rot, p0]
    rw [← this]; exact hrot_dist p0 p1 hp01
  have hq02 : unitDist p0 (rot p2) := by
    have : rot p0 = p0 := by simp [rot, p0]
    rw [← this]; exact hrot_dist p0 p2 hp02
  have hq12 : unitDist (rot p1) (rot p2) := hrot_dist p1 p2 hp12
  have hq13 : unitDist (rot p1) (rot p3) := hrot_dist p1 p3 hp13
  have hq23 : unitDist (rot p2) (rot p3) := hrot_dist p2 p3 hp23
  have hp3q3 : unitDist p3 (rot p3) := by
    unfold unitDist
    simp only [rot, p3, cosT, sinT]
    nlinarith
  have c01 := hc _ _ hp01
  have c02 := hc _ _ hp02
  have c12 := hc _ _ hp12
  have c13 := hc _ _ hp13
  have c23 := hc _ _ hp23
  have d01 := hc _ _ hq01
  have d02 := hc _ _ hq02
  have d12 := hc _ _ hq12
  have d13 := hc _ _ hq13
  have d23 := hc _ _ hq23
  have cpq := hc _ _ hp3q3
  omega

/-- Any `k` realizing `HadwigerNelsonChromaticNumber k` satisfies `4 ≤ k`. -/
theorem four_le_of_HadwigerNelsonChromaticNumber {k : ℕ}
    (hk : HadwigerNelsonChromaticNumber k) : 4 ≤ k := by
  by_contra hlt
  have hle : k ≤ 3 := by omega
  obtain ⟨c, hc⟩ := hk.1
  apply not_three_colorable
  refine ⟨fun p => Fin.castLE hle (c p), fun p q hpq h_eq => ?_⟩
  exact hc p q hpq (Fin.ext (by simpa using congrArg Fin.val h_eq))

end PostMillenniumProblems.Combinatorics
