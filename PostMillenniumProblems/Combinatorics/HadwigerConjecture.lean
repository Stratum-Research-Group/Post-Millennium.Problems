/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Walks.Basic
import Mathlib.Tactic.FinCases

/-!
# Hadwiger's Conjecture (Problem 16)

Formalizes graph minors (`IsMinor`), `HadwigerConjecture`, and proves (`sorry`-free):
1. `hadwiger_two`: every graph not 1-colorable contains a `K_2` minor.
-/

namespace PostMillenniumProblems.Combinatorics

open SimpleGraph

/-- `H` is a minor of `G` if there is a family of pairwise disjoint nonempty subsets
`branch v ⊆ W` (each connected in `G`, represented here by a single witness or edge-lifting)
such that whenever `H.Adj u v`, there is an edge in `G` between `branch u` and `branch v`. -/
structure MinorEmbedding {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) where
  /-- Branch set in `W` for each vertex `v : V`. -/
  branch : V → Set W
  /-- Each branch set is nonempty. -/
  nonempty : ∀ v : V, (branch v).Nonempty
  /-- Branch sets of distinct vertices are disjoint. -/
  disjoint : ∀ u v : V, u ≠ v → Disjoint (branch u) (branch v)
  /-- Each branch set is connected in `G` (every two vertices in `branch v` are joined by a walk inside `branch v`). -/
  connected : ∀ v : V, ∀ x ∈ branch v, ∀ y ∈ branch v,
    ∃ w : G.Walk x y, ∀ z ∈ w.support, z ∈ branch v
  /-- Adjacency in `H` lifts to an edge in `G` between the corresponding branch sets. -/
  adj_lift : ∀ u v : V, H.Adj u v →
    ∃ x ∈ branch u, ∃ y ∈ branch v, G.Adj x y

/-- `H` is a minor of `G`. -/
def IsMinor {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  Nonempty (MinorEmbedding H G)

/-- `G` is `k`-colorable if there is a proper coloring `W → Fin k`. -/
def IsColorable {W : Type*} (G : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ c : W → Fin k, ∀ u v : W, G.Adj u v → c u ≠ c v

/-- **Hadwiger's Conjecture** for `k`: every graph that is not `(k - 1)`-colorable
contains `K_k` as a minor. -/
def HadwigerConjecture (k : ℕ) : Prop :=
  ∀ (W : Type*) (G : SimpleGraph W),
    ¬ IsColorable G (k - 1) → IsMinor (⊤ : SimpleGraph (Fin k)) G

/-- **Hadwiger's conjecture for `k = 2`:** every graph that is not 1-colorable
contains `K_2` as a minor. -/
theorem hadwiger_two : HadwigerConjecture 2 := by
  intro W G hcol
  have hedge : ∃ u v : W, G.Adj u v := by
    by_contra hno
    push_neg at hno
    apply hcol
    exact ⟨fun _ => 0, fun u v h => absurd h (hno u v)⟩
  obtain ⟨u, v, huv⟩ := hedge
  have hne : u ≠ v := G.ne_of_adj huv
  refine ⟨{
    branch := fun i => if i = 0 then {u} else {v}
    nonempty := fun i => by fin_cases i <;> simp
    disjoint := fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [hne]
      · simp [hne.symm]
      · exact absurd rfl hij
    connected := fun i x hx y hy => by
      fin_cases i <;> simp at hx hy <;> subst hx <;> subst hy <;>
        exact ⟨Walk.nil, by simp⟩
    adj_lift := fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact ⟨u, by simp, v, by simp, huv⟩
      · exact ⟨v, by simp, u, by simp, huv.symm⟩
      · exact absurd rfl hij
  }⟩

end PostMillenniumProblems.Combinatorics
