/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Real.Basic

/-!
# Bunkbed Conjecture (Problem 19 — Refuted, PNAS 2025)

Formalizes the bunkbed graph `bunkbedGraph G` on `V × Bool` and the
`BunkbedConjecture` statement (refuted by Gladkov, Pak, and Zimin, *PNAS* 2025).
-/

namespace PostMillenniumProblems.Combinatorics

/-- The bunkbed graph `G □ K₂` on `V × Bool`: horizontal edges within each layer
`V × {b}` and vertical edges `(v, false) ~ (v, true)`. -/
def bunkbedGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) :=
  SimpleGraph.fromRel (fun x y => (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2))

theorem bunkbedGraph_vertical_adj {V : Type*} (G : SimpleGraph V) (v : V) :
    (bunkbedGraph G).Adj (v, false) (v, true) := by
  simp [bunkbedGraph, SimpleGraph.fromRel]

theorem bunkbedGraph_horizontal_adj {V : Type*} (G : SimpleGraph V) {u v : V} (b : Bool)
    (h : G.Adj u v) : (bunkbedGraph G).Adj (u, b) (v, b) := by
  simp [bunkbedGraph, SimpleGraph.fromRel, h, G.ne_of_adj h]

/-- **Bunkbed Conjecture (refuted, PNAS 2025):** under independent bond percolation
on `bunkbedGraph G`, `ℙ((u, false) ↔ (v, false)) ≥ ℙ((u, false) ↔ (v, true))`. -/
def BunkbedConjecture
    (connProb : ∀ {V : Type} [Fintype V], SimpleGraph (V × Bool) →
      (V × Bool) → (V × Bool) → ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v : V),
    connProb (bunkbedGraph G) (u, false) (v, true) ≤
      connProb (bunkbedGraph G) (u, false) (v, false)

end PostMillenniumProblems.Combinatorics
