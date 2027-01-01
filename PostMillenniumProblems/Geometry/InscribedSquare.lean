/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Inscribed Square Problem / Toeplitz' Conjecture (Problem 18)

Formalizes `IsSquare` in `ℝ × ℝ` and `InscribedSquareConjecture` for Jordan curves
(continuous, 1-periodic, injective on `[0, 1)`).
-/

namespace PostMillenniumProblems.Geometry

/-- Four points `p₁, p₂, p₃, p₄ ∈ ℝ²` form a non-degenerate square in cyclic order. -/
def IsSquare (p₁ p₂ p₃ p₄ : ℝ × ℝ) : Prop :=
  let d2 := fun (a b : ℝ × ℝ) => (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2
  0 < d2 p₁ p₂ ∧
  d2 p₁ p₂ = d2 p₂ p₃ ∧
  d2 p₂ p₃ = d2 p₃ p₄ ∧
  d2 p₃ p₄ = d2 p₄ p₁ ∧
  d2 p₁ p₃ = 2 * d2 p₁ p₂ ∧
  d2 p₂ p₄ = 2 * d2 p₁ p₂

/-- **Inscribed Square Problem (Toeplitz' Conjecture):** every Jordan curve in `ℝ²`
contains the four vertices of a square. -/
def InscribedSquareConjecture : Prop :=
  ∀ γ : ℝ → ℝ × ℝ,
    Continuous γ →
    (∀ t : ℝ, γ (t + 1) = γ t) →
    (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < 1 → 0 ≤ t₂ → t₂ < 1 → γ t₁ = γ t₂ → t₁ = t₂) →
    ∃ t₁ t₂ t₃ t₄ : ℝ,
      IsSquare (γ t₁) (γ t₂) (γ t₃) (γ t₄)

/-- The unit square `(0,0), (1,0), (1,1), (0,1)` satisfies `IsSquare`. -/
theorem isSquare_unit : IsSquare (0, 0) (1, 0) (1, 1) (0, 1) := by
  unfold IsSquare
  norm_num

/-- Cyclic rotation of vertices preserves `IsSquare`. -/
theorem isSquare_rot90 {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsSquare p₁ p₂ p₃ p₄) :
    IsSquare p₂ p₃ p₄ p₁ := by
  rcases h with ⟨hpos, h12, h23, h34, h13, h24⟩
  refine ⟨by linarith, h23, h34, h12.trans (h23.trans h34) |>.symm, ?_, ?_⟩
  · linarith
  · have : (p₃.1 - p₁.1) ^ 2 + (p₃.2 - p₁.2) ^ 2 =
        (p₁.1 - p₃.1) ^ 2 + (p₁.2 - p₃.2) ^ 2 := by ring
    linarith

/-- Reversing the cyclic order of vertices preserves `IsSquare`. -/
theorem isSquare_rev {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsSquare p₁ p₂ p₃ p₄) :
    IsSquare p₄ p₃ p₂ p₁ := by
  unfold IsSquare at h ⊢
  dsimp only at h ⊢
  rcases h with ⟨hpos, h12, h23, h34, h13, h24⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The unit circle `(cos (2πt), sin (2πt))` contains an inscribed square at
`t = 0, 1/4, 1/2, 3/4`. -/
theorem unitCircle_has_inscribed_square :
    let γ : ℝ → ℝ × ℝ := fun t => (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))
    ∃ t₁ t₂ t₃ t₄ : ℝ, IsSquare (γ t₁) (γ t₂) (γ t₃) (γ t₄) := by
  refine ⟨0, 1 / 4, 1 / 2, 3 / 4, ?_⟩
  unfold IsSquare
  simp only [mul_zero, Real.cos_zero, Real.sin_zero]
  have h1 : (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have h2 : (2 : ℝ) * Real.pi * (1 / 2) = Real.pi := by ring
  have h3 : (2 : ℝ) * Real.pi * (3 / 4) = Real.pi + Real.pi / 2 := by ring
  rw [h1, h2, h3, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi, Real.sin_pi]
  norm_num

end PostMillenniumProblems.Geometry
