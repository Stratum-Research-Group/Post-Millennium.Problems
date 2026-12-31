/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Data.Finset.Card

/-!
# Union-Closed Sets Conjecture / Frankl's Conjecture (Problem 11)

Formalizes `IsUnionClosed`, `FranklConjecture`, and proves (`sorry`-free):
1. `frankl_of_singleton_mem`: if `F` is union-closed and `{x} ∈ F`, then `x` belongs to at least
   half of the sets in `F` (via the injection `A ↦ A ∪ {x}` from `{A ∈ F | x ∉ A}` to `{A ∈ F | x ∈ A}`).
-/

namespace PostMillenniumProblems.Combinatorics

/-- A family `F` of finite sets is union-closed if `A ∪ B ∈ F` for all `A, B ∈ F`. -/
def IsUnionClosed {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- **Frankl's Union-Closed Sets Conjecture:** every nonempty finite union-closed family
not equal to `{∅}` contains an element belonging to at least half of its sets. -/
def FranklConjecture.{u} : Prop :=
  ∀ (α : Type u) [DecidableEq α] (F : Finset (Finset α)),
    IsUnionClosed F → F.Nonempty → F ≠ {∅} →
      ∃ x : α, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card

/-- **Singleton-element case of Frankl's conjecture:** if `F` is union-closed and
contains a singleton `{x}`, then `x` belongs to at least half of the sets in `F`. -/
theorem frankl_of_singleton_mem {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (hF : IsUnionClosed F) {x : α} (hx : ({x} : Finset α) ∈ F) :
    F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card := by
  have h_le : (F.filter (fun A => x ∉ A)).card ≤ (F.filter (fun A => x ∈ A)).card := by
    apply Finset.card_le_card_of_injOn (fun A => A ∪ {x})
    · intro A hA
      simp only [Finset.mem_coe, Finset.mem_filter] at hA ⊢
      exact ⟨hF A hA.1 {x} hx, by simp⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
      have h1 : (A₁ ∪ {x}).erase x = A₁ := by
        simp [Finset.erase_union_distrib, hA₁.2]
      have h2 : (A₂ ∪ {x}).erase x = A₂ := by
        simp [Finset.erase_union_distrib, hA₂.2]
      calc A₁ = (A₁ ∪ {x}).erase x := h1.symm
        _ = (A₂ ∪ {x}).erase x := congrArg (fun S => Finset.erase S x) heq
        _ = A₂ := h2
  have h_part : (F.filter (fun A => x ∈ A)).card + (F.filter (fun A => x ∉ A)).card = F.card :=
    Finset.card_filter_add_card_filter_not (fun A => x ∈ A)
  omega

/-- **Singleton-family case of Frankl's conjecture:** if `F = {A}` with `A.Nonempty`,
any `x ∈ A` belongs to all (hence at least half) of the sets in `F`. -/
theorem frankl_singleton {α : Type*} [DecidableEq α]
    {A : Finset α} (hA : A.Nonempty) :
    ∃ x : α, ({A} : Finset (Finset α)).card ≤
      2 * (({A} : Finset (Finset α)).filter (fun B => x ∈ B)).card := by
  obtain ⟨x, hx⟩ := hA
  refine ⟨x, ?_⟩
  simp [Finset.filter_singleton, hx]

end PostMillenniumProblems.Combinatorics
