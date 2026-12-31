/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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

/-- Independent bond percolation connection probability `ℙ_p(x ↔ y)` on a finite graph `H`:
the sum over all edge subsets `S ⊆ E(H)` in which `x` reaches `y` of
`p ^ |S| * (1 - p) ^ (|E(H)| - |S|)`. -/
noncomputable def connProb {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℝ) (x y : W) : ℝ :=
  letI := Classical.propDecidable
  ∑ S ∈ H.edgeFinset.powerset,
    if (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable x y then
      p ^ S.card * (1 - p) ^ (H.edgeFinset.card - S.card)
    else 0

/-- **Bunkbed Conjecture (refuted, PNAS 2025):** under independent bond percolation
on `bunkbedGraph G`, `ℙ_p((u, false) ↔ (v, false)) ≥ ℙ_p((u, false) ↔ (v, true))`. -/
def BunkbedConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (p : ℝ), 0 ≤ p → p ≤ 1 →
    letI := Classical.decRel (bunkbedGraph G).Adj
    connProb (bunkbedGraph G) p (u, false) (v, true) ≤
      connProb (bunkbedGraph G) p (u, false) (v, false)

end PostMillenniumProblems.Combinatorics
