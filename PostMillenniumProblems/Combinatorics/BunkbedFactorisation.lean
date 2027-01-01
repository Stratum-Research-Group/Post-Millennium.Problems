/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import PostMillenniumProblems.Combinatorics.BunkbedConjecture

/-!
# Cut-Vertex / Disjoint-Edge-Set Factorisation for `connProb` (Problem 19)

Proves `connProb_factor_of_disjoint_edges`: when `H.edgeFinset` splits as a
disjoint union `E₁ ⊔ E₂` and reachability `x ↔ y` in `S` factors as
`(x ↔ w in S ∩ E₁) ∧ (w ↔ y in S ∩ E₂)`, `connProb H p x y` factors as the
product of the two marginal sums over `E₁.powerset` and `E₂.powerset`.
-/

namespace PostMillenniumProblems.Combinatorics

/-- **Disjoint-edge-set factorisation:** if `H.edgeFinset` is partitioned into
disjoint `E₁` and `E₂`, and reachability `x ↔ y` in any edge subset `S` is
equivalent to `x ↔ w` in `S ∩ E₁` and `w ↔ y` in `S ∩ E₂`, then `connProb H p x y`
factors as the product of the two marginal percolation sums. -/
theorem connProb_factor_of_disjoint_edges {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℝ) (x w y : W)
    (E₁ E₂ : Finset (Sym2 W))
    (h_disj : Disjoint E₁ E₂)
    (h_union : E₁ ∪ E₂ = H.edgeFinset)
    (h_reach : ∀ S : Finset (Sym2 W),
      letI := Classical.propDecidable
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable x y ↔
        (SimpleGraph.fromEdgeSet ((S ∩ E₁ : Finset (Sym2 W)) : Set (Sym2 W))).Reachable x w ∧
        (SimpleGraph.fromEdgeSet ((S ∩ E₂ : Finset (Sym2 W)) : Set (Sym2 W))).Reachable w y) :
    letI := Classical.propDecidable
    connProb H p x y =
      (∑ S₁ ∈ E₁.powerset,
        (if (SimpleGraph.fromEdgeSet (S₁ : Set (Sym2 W))).Reachable x w then (1 : ℝ) else 0) *
          p ^ S₁.card * (1 - p) ^ (E₁.card - S₁.card)) *
      (∑ S₂ ∈ E₂.powerset,
        (if (SimpleGraph.fromEdgeSet (S₂ : Set (Sym2 W))).Reachable w y then (1 : ℝ) else 0) *
          p ^ S₂.card * (1 - p) ^ (E₂.card - S₂.card)) := by
  unfold connProb
  have h_card_univ : H.edgeFinset.card = E₁.card + E₂.card := by
    rw [← h_union, Finset.card_union_of_disjoint h_disj]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  symm
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun q _ => q.1 ∪ q.2) ?_ ?_ ?_ ?_
  · intro ⟨S₁, S₂⟩ hq
    simp only [Finset.mem_product, Finset.mem_powerset] at hq
    dsimp only
    rw [Finset.mem_powerset]
    have h_sub : S₁ ∪ S₂ ⊆ E₁ ∪ E₂ :=
      Finset.union_subset (hq.1.trans Finset.subset_union_left)
        (hq.2.trans Finset.subset_union_right)
    rw [h_union] at h_sub
    convert h_sub
  · intro ⟨S₁, S₂⟩ h₁ ⟨T₁, T₂⟩ h₂ heq
    simp only [Finset.mem_product, Finset.mem_powerset] at h₁ h₂
    dsimp only at heq
    have h_inter1 : (S₁ ∪ S₂) ∩ E₁ = S₁ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim id fun h2 => absurd haE (Finset.disjoint_right.mp h_disj (h₁.2 h2)),
             fun ha => ⟨Or.inl ha, h₁.1 ha⟩⟩
    have h_inter2 : (S₁ ∪ S₂) ∩ E₂ = S₂ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim (fun h1 => absurd haE (Finset.disjoint_left.mp h_disj (h₁.1 h1))) id,
             fun ha => ⟨Or.inr ha, h₁.2 ha⟩⟩
    have h_inter1' : (T₁ ∪ T₂) ∩ E₁ = T₁ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim id fun h2 => absurd haE (Finset.disjoint_right.mp h_disj (h₂.2 h2)),
             fun ha => ⟨Or.inl ha, h₂.1 ha⟩⟩
    have h_inter2' : (T₁ ∪ T₂) ∩ E₂ = T₂ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim (fun h1 => absurd haE (Finset.disjoint_left.mp h_disj (h₂.1 h1))) id,
             fun ha => ⟨Or.inr ha, h₂.2 ha⟩⟩
    ext1
    · rw [← h_inter1, ← h_inter1', heq]
    · rw [← h_inter2, ← h_inter2', heq]
  · intro S hS
    rw [Finset.mem_powerset] at hS
    have hS' : S ⊆ E₁ ∪ E₂ := by
      rw [h_union]
      convert hS
    refine ⟨(S ∩ E₁, S ∩ E₂), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS']
  · intro ⟨S₁, S₂⟩ hmem
    simp only [Finset.mem_product, Finset.mem_powerset] at hmem
    have hS1_le : S₁.card ≤ E₁.card := Finset.card_le_card hmem.1
    have hS2_le : S₂.card ≤ E₂.card := Finset.card_le_card hmem.2
    have h_disj_S : Disjoint S₁ S₂ := h_disj.mono hmem.1 hmem.2
    have h_card_S : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint h_disj_S
    have h_inter1 : (S₁ ∪ S₂) ∩ E₁ = S₁ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim id fun h2 => absurd haE (Finset.disjoint_right.mp h_disj (hmem.2 h2)),
             fun ha => ⟨Or.inl ha, hmem.1 ha⟩⟩
    have h_inter2 : (S₁ ∪ S₂) ∩ E₂ = S₂ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim (fun h1 => absurd haE (Finset.disjoint_left.mp h_disj (hmem.1 h1))) id,
             fun ha => ⟨Or.inr ha, hmem.2 ha⟩⟩
    have h_sub_card : H.edgeFinset.card - (S₁ ∪ S₂).card =
        (E₁.card - S₁.card) + (E₂.card - S₂.card) := by
      omega
    have h_reach_S :
        (SimpleGraph.fromEdgeSet ((S₁ ∪ S₂ : Finset (Sym2 W)) : Set (Sym2 W))).Reachable x y ↔
        (SimpleGraph.fromEdgeSet (S₁ : Set (Sym2 W))).Reachable x w ∧
        (SimpleGraph.fromEdgeSet (S₂ : Set (Sym2 W))).Reachable w y := by
      have h0 := h_reach (S₁ ∪ S₂)
      convert h0 using 2
      · exact iff_of_eq (congrArg (fun T : Set (Sym2 W) =>
          (SimpleGraph.fromEdgeSet T).Reachable x w) (by ext a; simp; exact ⟨fun ha => ⟨Or.inl ha, hmem.1 ha⟩, fun ⟨ha, haE⟩ => ha.elim id fun h2 => absurd haE (Finset.disjoint_right.mp h_disj (hmem.2 h2))⟩))
      · exact iff_of_eq (congrArg (fun T : Set (Sym2 W) =>
          (SimpleGraph.fromEdgeSet T).Reachable w y) (by ext a; simp; exact ⟨fun ha => ⟨Or.inr ha, hmem.2 ha⟩, fun ⟨ha, haE⟩ => ha.elim (fun h1 => absurd haE (Finset.disjoint_left.mp h_disj (hmem.1 h1))) id⟩))
    dsimp only
    split_ifs with h1 h2 h3
    · have h_sub_card' :
          (@SimpleGraph.edgeFinset W H
            (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
              fun a b => Classical.propDecidable (H.Adj a b))).card - (S₁ ∪ S₂).card =
          (E₁.card - S₁.card) + (E₂.card - S₂.card) := by
        convert h_sub_card
      rw [h_sub_card', h_card_S, pow_add, pow_add]
      ring
    · exact absurd (h_reach_S.mpr ⟨h1, h2⟩) h3
    · exact absurd (h_reach_S.mp ‹_›).2 h2
    · simp
    · exact absurd (h_reach_S.mp ‹_›).1 h1
    · simp
    · exact absurd (h_reach_S.mp ‹_›).1 h1
    · simp

end PostMillenniumProblems.Combinatorics
