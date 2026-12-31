/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Topology.Basic
import Mathlib.Topology.Instances.Real
import Mathlib.Data.Real.Basic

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

end PostMillenniumProblems.Geometry
