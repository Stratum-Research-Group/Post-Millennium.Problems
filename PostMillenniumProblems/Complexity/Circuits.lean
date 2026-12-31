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

/-- Remap wire references in a gate along `f : Fin m → Fin m'`. -/
def Gate.weaken {n m m' : ℕ} (f : Fin m → Fin m') : Gate n m → Gate n m'
  | .input i => .input i
  | .const b => .const b
  | .not i => .not (f i)
  | .and i j => .and (f i) (f j)
  | .or i j => .or (f i) (f j)

/-- Evaluating a weakened gate agrees with evaluating the original gate on pulled-back wires. -/
theorem Gate.eval_weaken {n m m' : ℕ} (f : Fin m → Fin m') (g : Gate n m)
    (inp : Fin n → Bool) (wires' : Fin m' → Bool) :
    (g.weaken f).eval inp wires' = g.eval inp (fun i => wires' (f i)) := by
  cases g <;> rfl

/-- Concatenate two circuits: `c₁` followed by `c₂` (with `c₂`'s wires shifted by `a`). -/
def Circuit.append {n a : ℕ} (c₁ : Circuit n a) : {b : ℕ} → Circuit n b → Circuit n (a + b)
  | 0, .nil => c₁
  | _ + 1, .cons g rest => .cons (g.weaken (Fin.natAdd a)) (c₁.append rest)

/-- Build a circuit of size `M` from a family of gates `∀ i : Fin M, Gate n i`. -/
def Circuit.ofFn {n : ℕ} : {M : ℕ} → (∀ i : Fin M, Gate n i) → Circuit n M
  | 0, _ => .nil
  | M + 1, f =>
    .cons (f ⟨M, Nat.lt_succ_self M⟩) (Circuit.ofFn fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

/-- Single-gate circuit of size `1`. -/
def Circuit.ofGate {n m : ℕ} (g : Gate n m) : Circuit n (m + 1) → Circuit n (m + 1) :=
  fun _ => .cons g (Circuit.ofFn fun _ => .const false)

/-- Single-gate `const` circuit of size `1`. -/
def Circuit.const1 (n : ℕ) (b : Bool) : Circuit n 1 :=
  .cons (.const b) .nil

/-- Single-gate `input` circuit of size `1`. -/
def Circuit.input1 {n : ℕ} (i : Fin n) : Circuit n 1 :=
  .cons (.input i) .nil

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
