/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# P vs NP Successor: Non-Uniform Circuit Lower Bounds (Post-Millennium Problem 7)

Formalizes the non-uniform circuit-complexity frontier (`NP ⊈ P/poly`),
proving (`sorry`-free):
1. `np_not_in_ppoly_implies_p_ne_np`: if `NP` is not contained in `P/poly`, then `P ≠ NP`.
2. `exists_hard_boolean_function`: by counting, if the number of circuits of size $\le S$
   is strictly less than $2^{2^n}$, there exists a Boolean function on $n$ bits not
   computed by any circuit of size $\le S$.
-/

namespace PostMillenniumProblems.Complexity

/-- Boolean functions on $n$ bits. -/
abbrev BooleanFunction (n : ℕ) : Type := (Fin n → Bool) → Bool

/-- Counting argument: if `C` is a finite type of circuits with `Fintype.card C < 2 ^ (2 ^ n)`,
then for any evaluation map `eval : C → BooleanFunction n`, there exists a Boolean function
on $n$ bits not computed by any circuit in `C`. -/
theorem exists_hard_boolean_function {n : ℕ} {C : Type*} [Fintype C]
    (eval : C → BooleanFunction n)
    (h_card : Fintype.card C < 2 ^ (2 ^ n)) :
    ∃ f : BooleanFunction n, ∀ c : C, eval c ≠ f := by
  by_contra h_all
  push_neg at h_all
  have h_surj : Function.Surjective eval := h_all
  have h_le : Fintype.card (BooleanFunction n) ≤ Fintype.card C :=
    Fintype.card_le_of_surjective eval h_surj
  have h_bf : Fintype.card (BooleanFunction n) = 2 ^ (2 ^ n) := by
    simp [BooleanFunction]
  omega

/-- Abstract complexity-class model containing `P`, `NP`, and `P/poly`. -/
structure ComplexityModel where
  /-- Type of decision problems (languages). -/
  Language : Type*
  /-- Membership in `P`. -/
  inP : Language → Prop
  /-- Membership in `NP`. -/
  inNP : Language → Prop
  /-- Membership in `P/poly`. -/
  inPPoly : Language → Prop
  /-- Every language in `P` is in `P/poly`. -/
  p_subset_ppoly : ∀ L : Language, inP L → inPPoly L

/-- `NP ⊈ P/poly`. -/
def NPNotInPPoly (M : ComplexityModel) : Prop :=
  ∃ L : M.Language, M.inNP L ∧ ¬ M.inPPoly L

/-- `P ≠ NP`. -/
def PNeNP (M : ComplexityModel) : Prop :=
  ∃ L : M.Language, M.inNP L ∧ ¬ M.inP L

/-- **Circuit lower bounds imply `P ≠ NP`:** if `NP ⊈ P/poly`, then `P ≠ NP`. -/
theorem np_not_in_ppoly_implies_p_ne_np (M : ComplexityModel)
    (h : NPNotInPPoly M) : PNeNP M := by
  obtain ⟨L, hNP, hnPPoly⟩ := h
  exact ⟨L, hNP, fun hP => hnPPoly (M.p_subset_ppoly L hP)⟩

/-- Concrete Boolean circuits over `n` input variables. -/
inductive Circuit (n : ℕ) : Type
  | input : Fin n → Circuit n
  | const : Bool → Circuit n
  | not : Circuit n → Circuit n
  | and : Circuit n → Circuit n → Circuit n
  | or : Circuit n → Circuit n → Circuit n
  deriving DecidableEq

namespace Circuit

/-- Number of gates/leaves in a circuit. -/
def size {n : ℕ} : Circuit n → ℕ
  | input _ => 1
  | const _ => 1
  | not c => c.size + 1
  | and c₁ c₂ => c₁.size + c₂.size + 1
  | or c₁ c₂ => c₁.size + c₂.size + 1

/-- Every circuit has positive size. -/
theorem size_pos {n : ℕ} (c : Circuit n) : 0 < c.size := by
  cases c <;> simp [size] <;> omega

/-- Semantics of a Boolean circuit on `n` input bits. -/
def eval {n : ℕ} : Circuit n → BooleanFunction n
  | input i => fun x => x i
  | const b => fun _ => b
  | not c => fun x => !(c.eval x)
  | and c₁ c₂ => fun x => c₁.eval x && c₂.eval x
  | or c₁ c₂ => fun x => c₁.eval x || c₂.eval x

end Circuit

end PostMillenniumProblems.Complexity
