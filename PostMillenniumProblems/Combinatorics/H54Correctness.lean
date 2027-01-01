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

/-- `H54` has exactly `130` edges: `50` path edges plus `20 + 30 + 30` spoke edges. -/
theorem h54_graph_edge_count : H54.edgeFinset.card = 130 := by
  let pathEdges : Finset (Sym2 (Fin 54)) :=
    (Finset.range 50).image (fun i =>
      if hi : i < 50 then s(⟨i, by omega⟩, ⟨i + 1, by omega⟩) else s(0, 0))
  have h_path_card : pathEdges.card = 50 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range 50
    · intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      simp only [hi, hj, ↓reduceDIte, Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · have := congrArg Fin.val ha; simp at this; exact this
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; simp at *; omega
  have h_union : H54.edgeFinset =
      pathEdges ∪ (h54SpokeEdges 0 0 50 ∪ (h54SpokeEdges 1 0 50 ∪ h54SpokeEdges 2 0 50)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        Finset.mem_image, Finset.mem_range, h54SpokeEdges, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, pathEdges]
      constructor
      · intro hadj
        have hadj' : h54Adj a b = true := hadj
        simp only [h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadj'
        rcases hadj' with (((⟨ha, hb⟩ | ⟨hb, ha⟩) | ⟨ha, hb⟩) | ⟨hb, ha⟩)
        · left; refine ⟨a.1, ha, ?_⟩
          simp [ha, Fin.ext_iff, hb]
        · left; refine ⟨b.1, hb, ?_⟩
          simp [hb, Fin.ext_iff, ha]
        · right
          rcases hb with (⟨hb51, hsp⟩ | ⟨hb52, hsp⟩) | ⟨hb53, hsp⟩
          · left; exact ⟨hadj, ⟨a.1, ha⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, hb51]⟩
          · right; left; exact ⟨hadj, ⟨a.1, ha⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, hb52]⟩
          · right; right; exact ⟨hadj, ⟨a.1, ha⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, hb53]⟩
        · right
          rcases ha with (⟨ha51, hsp⟩ | ⟨ha52, hsp⟩) | ⟨ha53, hsp⟩
          · left; exact ⟨hadj, ⟨b.1, hb⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, ha51]⟩
          · right; left; exact ⟨hadj, ⟨b.1, hb⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, ha52]⟩
          · right; right; exact ⟨hadj, ⟨b.1, hb⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, ha53]⟩
      · rintro (⟨i, hi, heq⟩ | ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩)
        · simp only [hi, ↓reduceDIte, Sym2.eq_iff] at heq
          change h54Adj a b = true
          simp only [h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; left; left; exact ⟨by rw [← ha]; exact hi, by rw [← ha, ← hb]⟩
          · left; left; right; exact ⟨by rw [← ha]; exact hi, by rw [← ha, ← hb]⟩
        · exact h0
        · exact h1
        · exact h2
  have h_disj_p : Disjoint pathEdges (h54SpokeEdges 0 0 50 ∪ (h54SpokeEdges 1 0 50 ∪ h54SpokeEdges 2 0 50)) := by
    rw [Finset.disjoint_left]
    intro e hp hs
    simp only [pathEdges, Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    simp only [hi, ↓reduceDIte] at hs
    simp only [Finset.mem_union, h54SpokeEdges, Finset.mem_filter, Sym2.eq_iff] at hs
    rcases hs with ⟨_, j, _, _, h⟩ | ⟨_, j, _, _, h⟩ | ⟨_, j, _, _, h⟩ <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;> simp at * <;> omega
  have h_disj_0 : Disjoint (h54SpokeEdges 0 0 50) (h54SpokeEdges 1 0 50 ∪ h54SpokeEdges 2 0 50) := by
    rw [Finset.disjoint_left]
    intro e h0 h12
    simp only [h54SpokeEdges, Finset.mem_filter] at h0
    obtain ⟨_, i, _, _, rfl⟩ := h0
    simp only [Finset.mem_union, h54SpokeEdges, Finset.mem_filter, Sym2.eq_iff] at h12
    rcases h12 with ⟨_, j, _, _, h⟩ | ⟨_, j, _, _, h⟩ <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;> simp at * <;> omega
  have h_disj_12 : Disjoint (h54SpokeEdges 1 0 50) (h54SpokeEdges 2 0 50) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [h54SpokeEdges, Finset.mem_filter] at h1 h2
    obtain ⟨_, i, _, _, rfl⟩ := h1
    obtain ⟨_, j, _, _, hj⟩ := h2
    rw [Sym2.eq_iff] at hj
    rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have := congrArg Fin.val ha; have := congrArg Fin.val hb; simp at *
    · have := congrArg Fin.val ha; have := congrArg Fin.val hb; simp at *; omega
  rw [h_union, Finset.card_union_of_disjoint h_disj_p,
    Finset.card_union_of_disjoint h_disj_0, Finset.card_union_of_disjoint h_disj_12,
    h_path_card,
    h54_spoke_count_eq 0 0 50 (Nat.zero_le _) (by decide),
    h54_spoke_count_eq 1 0 50 (Nat.zero_le _) (by decide),
    h54_spoke_count_eq 2 0 50 (Nat.zero_le _) (by decide)]
  decide

/-- Prefix edge set `E_t` for `t : ℕ`: all edges of `H54` whose endpoints lie in
`{0..t} ∪ {51, 52, 53}`. -/
def prefixEdges (t : ℕ) : Finset (Sym2 (Fin 54)) :=
  H54.edgeFinset.filter fun e => ∀ v ∈ e, v.1 ≤ t ∨ 51 ≤ v.1

/-- The five terminal vertices `{A, B, C, u, v}` in `Fin 54`:
`0 ↦ 51 (A)`, `1 ↦ 52 (B)`, `2 ↦ 53 (C)`, `3 ↦ 0 (u)`, `4 ↦ 50 (v)`. -/
def terminalIdx (i : Fin 5) : Fin 54 :=
  match i.1 with
  | 0 => ⟨51, by decide⟩
  | 1 => ⟨52, by decide⟩
  | 2 => ⟨53, by decide⟩
  | 3 => ⟨0, by decide⟩
  | _ => ⟨50, by decide⟩

/-- Canonical RGS of the connectivity partition on `{A, B, C, u, v}` induced by
an edge subset `S : Finset (Sym2 (Fin 54))`. -/
noncomputable def inducedPartition (S : Finset (Sym2 (Fin 54))) : RGS :=
  letI := Classical.propDecidable
  let G := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))
  let raw : List ℕ := (List.finRange 5).map fun i =>
    (List.finRange 5).findIdx (fun j => decide (G.Reachable (terminalIdx i) (terminalIdx j)))
  normalizeRGS raw

/-- Mathematical `D_t(π)` at `a = c = 1`: the number of subsets `S ⊆ prefixEdges t`
whose induced connectivity partition on `{A, B, C, u, v}` is `π`. -/
noncomputable def mathD (t : ℕ) (π : RGS) : ℕ :=
  letI := Classical.propDecidable
  ((prefixEdges t).powerset.filter (fun S => inducedPartition S == π)).card

/-- At `t = 50`, `prefixEdges 50` is the entire edge set `H54.edgeFinset`. -/
theorem prefixEdges_50 : prefixEdges 50 = H54.edgeFinset := by
  ext e
  simp only [prefixEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  exact ⟨fun h => h.1, fun h => ⟨h, fun v _ => by have := v.2; omega⟩⟩

/-- Consequently, `(prefixEdges 50).card = 130`. -/
theorem prefixEdges_card_50 : (prefixEdges 50).card = 130 := by
  rw [prefixEdges_50, h54_graph_edge_count]

end PostMillenniumProblems.Combinatorics.H54Correctness
