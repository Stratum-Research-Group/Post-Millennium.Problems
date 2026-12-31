import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation

namespace PostMillenniumProblems.Complexity

/-- A gate in a Boolean circuit with `n` inputs and `m` previously computed wires. -/
inductive Gate (n m : ℕ) : Type
  | input : Fin n → Gate n m
  | const : Bool → Gate n m
  | not : Fin m → Gate n m
  | and : Fin m → Fin m → Gate n m
  | or : Fin m → Fin m → Gate n m

/-- Evaluate a single gate given the `n` inputs and `m` prior wire values. -/
def Gate.eval {n m : ℕ} (inp : Fin n → Bool) (wires : Fin m → Bool) : Gate n m → Bool
  | .input i => inp i
  | .const b => b
  | .not i => !(wires i)
  | .and i j => wires i && wires j
  | .or i j => wires i || wires j

/-- A Boolean circuit on `n` input bits, represented as a straight-line sequence of gates.
The output is the value of the final wire (or `false` if empty). -/
inductive Circuit (n : ℕ) : ℕ → Type
  | nil : Circuit n 0
  | cons {m : ℕ} : Gate n m → Circuit n m → Circuit n (m + 1)

/-- Number of gates in a circuit. -/
def Circuit.size {n m : ℕ} (_ : Circuit n m) : ℕ := m

/-- Evaluate all wires of a circuit on input `inp : Fin n → Bool`. -/
def Circuit.evalWires {n : ℕ} : {m : ℕ} → Circuit n m → (Fin n → Bool) → (Fin m → Bool)
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .cons g rest, inp =>
    let wires := rest.evalWires inp
    Fin.snoc wires (g.eval inp wires)

/-- Output bit of a circuit on input `inp : Fin n → Bool` (the last wire, or `false` if empty). -/
def Circuit.eval {n : ℕ} : {m : ℕ} → Circuit n m → (Fin n → Bool) → Bool
  | 0, .nil, _ => false
  | m + 1, c, inp => c.evalWires inp ⟨m, Nat.lt_succ_self m⟩

/-- Non-uniform polynomial-size circuit family on `n` inputs. -/
structure PolyCircuitFamily (L : List Bool → Bool) : Type where
  sizeBound : Polynomial ℕ
  size : ℕ → ℕ
  circuit : ∀ n : ℕ, Circuit n (size n)
  size_le : ∀ n : ℕ, size n ≤ sizeBound.eval n
  correct : ∀ (n : ℕ) (x : Fin n → Bool), (circuit n).eval x = L (List.ofFn x)

/-- A language `L : List Bool → Bool` is in `P/poly` if it is decided by a non-uniform
family of polynomial-size Boolean circuits. -/
def InPPoly (L : List Bool → Bool) : Prop :=
  Nonempty (PolyCircuitFamily L)

end PostMillenniumProblems.Complexity
