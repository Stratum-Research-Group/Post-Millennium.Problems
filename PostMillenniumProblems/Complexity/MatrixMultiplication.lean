/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Matrix Multiplication Exponent `ω = 2` (Problem 15)

Formalizes Strassen's 1969 rank-7 decomposition of $2 \times 2$ matrix multiplication
over any commutative ring `R`, proving `strassenMul_eq_mul : strassenMul A B = A * B`.
-/

namespace PostMillenniumProblems.Complexity

/-- Strassen's 7-product algorithm for $2 \times 2$ matrix multiplication over a ring `R`. -/
def strassenMul {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  let m1 := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
  let m2 := (A 1 0 + A 1 1) * B 0 0
  let m3 := A 0 0 * (B 0 1 - B 1 1)
  let m4 := A 1 1 * (B 1 0 - B 0 0)
  let m5 := (A 0 0 + A 0 1) * B 1 1
  let m6 := (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
  let m7 := (A 0 1 - A 1 1) * (B 1 0 + B 1 1)
  Matrix.of fun i j => match i, j with
  | 0, 0 => m1 + m4 - m5 + m7
  | 0, 1 => m3 + m5
  | 1, 0 => m2 + m4
  | 1, 1 => m1 - m2 + m3 + m6

/-- **Strassen's 7-product identity:** `strassenMul A B = A * B` for all $2 \times 2$ matrices
over any ring `R` (showing 7 bilinear products suffice; Winograd's lower bound that 6 do not
is not shown here). -/
theorem strassenMul_eq_mul {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    strassenMul A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [strassenMul, Matrix.mul_apply, Fin.sum_univ_two] <;> noncomm_ring

/-- `MatMulRank R n r` holds if `n × n` matrix multiplication over `R` can be computed
with `r` bilinear multiplications. -/
def MatMulRank (R : Type*) [CommRing R] (n r : ℕ) : Prop :=
  ∃ (a b c : Fin r → Fin n → Fin n → R),
    ∀ (A B : Matrix (Fin n) (Fin n) R) (i j : Fin n),
      (A * B) i j =
        ∑ t : Fin r,
          (∑ p : Fin n, ∑ q : Fin n, a t p q * A p q) *
          (∑ p : Fin n, ∑ q : Fin n, b t p q * B p q) *
          c t i j

/-- Strassen's 7-product decomposition witnesses `MatMulRank R 2 7` over any `CommRing R`. -/
theorem matMulRank_two_seven (R : Type*) [CommRing R] : MatMulRank R 2 7 := by
  let a : Fin 7 → Fin 2 → Fin 2 → R := fun t p q =>
    match t.1, p.1, q.1 with
    | 0, 0, 0 => 1 | 0, 1, 1 => 1
    | 1, 1, 0 => 1 | 1, 1, 1 => 1
    | 2, 0, 0 => 1
    | 3, 1, 1 => 1
    | 4, 0, 0 => 1 | 4, 0, 1 => 1
    | 5, 1, 0 => 1 | 5, 0, 0 => -1
    | 6, 0, 1 => 1 | 6, 1, 1 => -1
    | _, _, _ => 0
  let b : Fin 7 → Fin 2 → Fin 2 → R := fun t p q =>
    match t.1, p.1, q.1 with
    | 0, 0, 0 => 1 | 0, 1, 1 => 1
    | 1, 0, 0 => 1
    | 2, 0, 1 => 1 | 2, 1, 1 => -1
    | 3, 1, 0 => 1 | 3, 0, 0 => -1
    | 4, 1, 1 => 1
    | 5, 0, 0 => 1 | 5, 0, 1 => 1
    | 6, 1, 0 => 1 | 6, 1, 1 => 1
    | _, _, _ => 0
  let c : Fin 7 → Fin 2 → Fin 2 → R := fun t i j =>
    match t.1, i.1, j.1 with
    | 0, 0, 0 => 1 | 0, 1, 1 => 1
    | 1, 1, 0 => 1 | 1, 1, 1 => -1
    | 2, 0, 1 => 1 | 2, 1, 1 => 1
    | 3, 0, 0 => 1 | 3, 1, 0 => 1
    | 4, 0, 0 => -1 | 4, 0, 1 => 1
    | 5, 1, 1 => 1
    | 6, 0, 0 => 1
    | _, _, _ => 0
  refine ⟨a, b, c, fun A B i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_seven, a, b, c] <;> ring

/-- The matrix multiplication exponent `ω` over `R`: the infimum of `ω : ℝ` such that
`n × n` matrix multiplication has bilinear rank `O(n^ω)`. -/
noncomputable def matrixMulExponent (R : Type*) [CommRing R] : ℝ :=
  sInf { ω : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ r : ℕ, MatMulRank R n r ∧ (r : ℝ) ≤ C * (n : ℝ) ^ ω }

/-- **Matrix Multiplication Exponent Conjecture:** `ω = 2` over a commutative ring `R`. -/
def MatrixMultiplicationConjecture (R : Type*) [CommRing R] : Prop :=
  matrixMulExponent R = 2

end PostMillenniumProblems.Complexity
