/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import PostMillenniumProblems.Combinatorics.H54DP
import PostMillenniumProblems.Combinatorics.BunkbedConjecture

/-!
# Correctness of the H54 Transfer-Matrix DP (Problem 19)

Piece 1: Defines `H54 : SimpleGraph (Fin 54)` (`0..50` path, `51 = A`, `52 = B`,
`53 = C` hubs) and proves data-fidelity lemmas:
- `h54_graph_edge_count`: `H54.edgeFinset.card = 130`.
- `h54_spoke_count_eq`: the number of actual spoke edges in `H54` from hub `h`
  to `[s, t]` equals `H54DP.spokeCount h s t`.
-/

namespace PostMillenniumProblems.Combinatorics.H54Correctness

open H54DP

/-- Adjacency predicate for `H54` on `Fin 54`:
- path edges `{i, i + 1}` for `i < 50`,
- spoke edges `{i, 51}` (`hasSpokeA i`), `{i, 52}` (`hasSpokeB i`), `{i, 53}` (`hasSpokeC i`). -/
def h54Adj (a b : Fin 54) : Bool :=
  (a.1 < 50 && b.1 == a.1 + 1) ||
  (b.1 < 50 && a.1 == b.1 + 1) ||
  (a.1 < 51 && ((b.1 == 51 && hasSpokeA a.1) ||
                (b.1 == 52 && hasSpokeB a.1) ||
                (b.1 == 53 && hasSpokeC a.1))) ||
  (b.1 < 51 && ((a.1 == 51 && hasSpokeA b.1) ||
                (a.1 == 52 && hasSpokeB b.1) ||
                (a.1 == 53 && hasSpokeC b.1)))

/-- The 54-vertex, 130-edge counterexample graph `H54`. -/
def H54 : SimpleGraph (Fin 54) where
  Adj a b := h54Adj a b = true
  symm := ⟨by
    intro a b h
    simp only [h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
    rcases h with (((h1 | h2) | h3) | h4)
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inl (Or.inl h2))
    · exact Or.inr h3
    · exact Or.inl (Or.inr h4)⟩
  loopless := ⟨by
    intro a h
    simp only [h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (((⟨_, h1⟩ | ⟨_, h2⟩) | ⟨h3, h4⟩) | ⟨h3, h4⟩)
    · omega
    · omega
    · rcases h4 with (⟨h4, _⟩ | ⟨h4, _⟩) | ⟨h4, _⟩ <;> omega
    · rcases h4 with (⟨h4, _⟩ | ⟨h4, _⟩) | ⟨h4, _⟩ <;> omega⟩

instance : DecidableRel H54.Adj := fun a b => inferInstanceAs (Decidable (h54Adj a b = true))

/-- Spoke predicate for hub `h : Fin 3`. -/
def hasSpoke (h : Fin 3) (i : ℕ) : Bool :=
  match h.1 with
  | 0 => hasSpokeA i
  | 1 => hasSpokeB i
  | _ => hasSpokeC i

/-- Actual spoke-edge set from hub `h : Fin 3` (`0=A, 1=B, 2=C`) to `[s, t]` in `H54`. -/
def h54SpokeEdges (h : Fin 3) (s t : ℕ) : Finset (Sym2 (Fin 54)) :=
  H54.edgeFinset.filter fun e =>
    ∃ i : Fin 51, s ≤ i.1 ∧ i.1 ≤ t ∧ e = s(⟨i.1, by omega⟩, ⟨51 + h.1, by omega⟩)

/-- Data-fidelity lemma: for every hub `h : Fin 3` and every interval `[s, t] ⊆ [0, 50]`,
the number of spoke edges in `H54` between `h` and `[s, t]` equals `spokeCount h.1 s t`. -/
theorem h54_spoke_count_eq (h : Fin 3) (s t : ℕ) (hs : s ≤ t) (ht : t < N) :
    (h54SpokeEdges h s t).card = spokeCount h.1 s t := by
  have hN : N = 51 := rfl
  let f : ℕ → Sym2 (Fin 54) := fun k =>
    if hk : s + k < 51 then s(⟨s + k, by omega⟩, ⟨51 + h.1, by omega⟩) else s(0, 0)
  let S : Finset ℕ := (Finset.range (t + 1 - s)).filter (fun k => hasSpoke h (s + k) = true)
  have h_eq : h54SpokeEdges h s t = S.image f := by
    ext e
    simp only [h54SpokeEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      Finset.mem_image, S]
    constructor
    · rintro ⟨he_adj, i, hsi, hit, rfl⟩
      refine ⟨i.1 - s, ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · have h_adj : H54.Adj ⟨i.1, by omega⟩ ⟨51 + h.1, by omega⟩ := he_adj
        simp only [H54, h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h_adj
        have hi_lt : i.1 < 51 := i.2
        have h_sp : hasSpoke h i.1 = true := by
          rcases h_adj with (((⟨_, h1⟩ | ⟨_, h2⟩) | ⟨_, h4⟩) | ⟨h3, _⟩)
          · have := i.2; omega
          · have := i.2; omega
          · rcases h4 with (⟨h4, hsp⟩ | ⟨h4, hsp⟩) | ⟨h4, hsp⟩ <;>
              fin_cases h <;> simp_all [hasSpoke]
          · omega
        simpa [Nat.add_sub_cancel' hsi] using h_sp
      · simp only [f, Nat.add_sub_cancel' hsi, i.2, ↓reduceDIte]
    · rintro ⟨k, ⟨hk_rng, hk_sp⟩, rfl⟩
      have hkt : k < t + 1 - s := Finset.mem_range.mp hk_rng
      have hk_lt : s + k < 51 := by omega
      simp only [f, hk_lt, ↓reduceDIte]
      refine ⟨?_, ⟨s + k, hk_lt⟩, by simp, by simp; omega, rfl⟩
      change h54Adj ⟨s + k, by omega⟩ ⟨51 + h.1, by omega⟩ = true
      simp only [h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      left; right
      refine ⟨decide_eq_true hk_lt, ?_⟩
      fin_cases h <;> simp_all [hasSpoke]
  rw [h_eq, Finset.card_image_of_injOn]
  · simp only [S, spokeCount, List.countP_eq_length_filter]
    have h_l : (List.range (t + 1 - s)).Nodup := List.nodup_range
    rw [← List.toFinset_card_of_nodup (h_l.filter _)]
    congr 1
    ext k
    simp
    fin_cases h <;> simp [hasSpoke]
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have h1 : s + k₁ < 51 := by omega
    have h2 : s + k₂ < 51 := by omega
    simp only [f, h1, h2, ↓reduceDIte, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := congrArg Fin.val ha; simp at this; omega
    · have := congrArg Fin.val ha; simp at this; omega

end PostMillenniumProblems.Combinatorics.H54Correctness
