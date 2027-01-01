import PostMillenniumProblems.Complexity.PolyTime
import PostMillenniumProblems.Complexity.Circuits

namespace PostMillenniumProblems.Complexity

open Turing

/-- Maximum number of `push` operations along any execution path of a `TM2.Stmt`. -/
def stmtMaxPush {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPush q
  | .peek _ _ q => stmtMaxPush q
  | .pop _ _ q => stmtMaxPush q
  | .load _ q => stmtMaxPush q
  | .branch _ q₁ q₂ => max (stmtMaxPush q₁) (stmtMaxPush q₂)
  | .goto _ => 0
  | .halt => 0

/-- Executing `TM2.stepAux` increases the length of any stack by at most `stmtMaxPush q`. -/
theorem tm2_stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | load f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtMaxPush]
    cases p v
    · exact le_trans (ih₂ v S) (by omega)
    · exact le_trans (ih₁ v S) (by omega)
  | goto _ =>
    simp [TM2.stepAux, stmtMaxPush]
  | halt =>
    simp [TM2.stepAux, stmtMaxPush]

/-- Maximum number of `push` operations in any single step of a `FinTM2` machine. -/
def finTM2MaxPush (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtMaxPush (tm.m l))

/-- Padded single step of a `FinTM2` machine: stutters on halted configurations. -/
def finTM2Step (tm : FinTM2) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : TM2.Cfg tm.Γ tm.Λ tm.σ :=
  (TM2.step tm.m c).getD c

/-- Each padded step of a `FinTM2` machine increases the length of any stack by at most
`finTM2MaxPush tm`. -/
theorem finTM2_step_stk_length_le (tm : FinTM2) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (k : tm.K) :
    ((finTM2Step tm c).stk k).length ≤ (c.stk k).length + finTM2MaxPush tm := by
  let _ := tm.ΛFin
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [finTM2Step, TM2.step]
  | some l =>
    simp only [finTM2Step, TM2.step, Option.getD_some]
    have h1 := tm2_stepAux_stk_length_le (tm.m l) v S k
    have h2 : stmtMaxPush (tm.m l) ≤ finTM2MaxPush tm :=
      Finset.le_sup (f := fun l => stmtMaxPush (tm.m l)) (Finset.mem_univ l)
    omega

/-- Run `finTM2Step` for `t` steps (total, stuttering once halted). -/
def finTM2StepN (tm : FinTM2) : ℕ → TM2.Cfg tm.Γ tm.Λ tm.σ → TM2.Cfg tm.Γ tm.Λ tm.σ
  | 0, c => c
  | t + 1, c => finTM2StepN tm t (finTM2Step tm c)

/-- Cumulative stack-length bound: after `t` padded steps, every stack's length increases by
at most `t * finTM2MaxPush tm`. -/
theorem finTM2_steps_stk_length_le (tm : FinTM2) (t : ℕ) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (k : tm.K) :
    ((finTM2StepN tm t c).stk k).length ≤ (c.stk k).length + t * finTM2MaxPush tm := by
  induction t generalizing c with
  | zero => simp [finTM2StepN]
  | succ t ih =>
    simp only [finTM2StepN]
    have h1 := finTM2_step_stk_length_le tm c k
    have h2 := ih (finTM2Step tm c)
    rw [Nat.succ_mul]
    omega

/-- Maximum number of atomic operations along any execution path of a `TM2.Stmt`. -/
def stmtMaxOps {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxOps q
  | .peek _ _ q => 1 + stmtMaxOps q
  | .pop _ _ q => 1 + stmtMaxOps q
  | .load _ q => 1 + stmtMaxOps q
  | .branch _ q₁ q₂ => 1 + max (stmtMaxOps q₁) (stmtMaxOps q₂)
  | .goto _ => 1
  | .halt => 1

/-- Maximum number of atomic operations in any single macro step of a `FinTM2` machine. -/
def finTM2MaxOps (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtMaxOps (tm.m l))

/-- Exact number of atomic operations executed by `TM2.stepAux q v S`. -/
def stmtOpsCount {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → σ → (∀ k, List (Γ k)) → ℕ
  | .push k f q, v, S => 1 + stmtOpsCount q v (Function.update S k (f v :: S k))
  | .peek k f q, v, S => 1 + stmtOpsCount q (f v (S k).head?) S
  | .pop k f q, v, S => 1 + stmtOpsCount q (f v (S k).head?) (Function.update S k (S k).tail)
  | .load f q, v, S => 1 + stmtOpsCount q (f v) S
  | .branch p q₁ q₂, v, S => 1 + (bif p v then stmtOpsCount q₁ v S else stmtOpsCount q₂ v S)
  | .goto _, _, _ => 1
  | .halt, _, _ => 1

/-- Every execution path of `TM2.stepAux` performs at most `stmtMaxOps q` atomic operations. -/
theorem stmtOpsCount_le_stmtMaxOps {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    stmtOpsCount q v S ≤ stmtMaxOps q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [stmtOpsCount, stmtMaxOps]
    have h := ih v (Function.update S k (f v :: S k))
    omega
  | peek k f q ih =>
    simp only [stmtOpsCount, stmtMaxOps]
    have h := ih (f v (S k).head?) S
    omega
  | pop k f q ih =>
    simp only [stmtOpsCount, stmtMaxOps]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    omega
  | load f q ih =>
    simp only [stmtOpsCount, stmtMaxOps]
    have h := ih (f v) S
    omega
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [stmtOpsCount, stmtMaxOps]
    cases p v
    · have h := ih₂ v S; simp; omega
    · have h := ih₁ v S; simp; omega
  | goto _ => simp [stmtOpsCount, stmtMaxOps]
  | halt => simp [stmtOpsCount, stmtMaxOps]

/-- Any macro step of `tm` performs at most `finTM2MaxOps tm` atomic operations. -/
theorem finTM2_step_ops_le (tm : FinTM2) (l : tm.Λ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    stmtOpsCount (tm.m l) v S ≤ finTM2MaxOps tm := by
  let _ := tm.ΛFin
  have h1 := stmtOpsCount_le_stmtMaxOps (tm.m l) v S
  have h2 : stmtMaxOps (tm.m l) ≤ finTM2MaxOps tm :=
    Finset.le_sup (f := fun l => stmtMaxOps (tm.m l)) (Finset.mem_univ l)
  omega

/-- Intermediate state `(v, S)` after executing `j` atomic operations of `TM2.stepAux`. -/
def stepAuxState {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*} :
    ℕ → TM2.Stmt Γ Λ σ → σ → (∀ k, List (Γ k)) → σ × (∀ k, List (Γ k))
  | 0, _, v, S => (v, S)
  | j + 1, .push k f q, v, S => stepAuxState j q v (Function.update S k (f v :: S k))
  | j + 1, .peek k f q, v, S => stepAuxState j q (f v (S k).head?) S
  | j + 1, .pop k f q, v, S => stepAuxState j q (f v (S k).head?) (Function.update S k (S k).tail)
  | j + 1, .load f q, v, S => stepAuxState j q (f v) S
  | j + 1, .branch p q₁ q₂, v, S =>
    bif p v then stepAuxState j q₁ v S else stepAuxState j q₂ v S
  | _ + 1, .goto _, v, S => (v, S)
  | _ + 1, .halt, v, S => (v, S)

/-- Per-layer stack-length bound: after `j` atomic operations, every stack's length is at most
its starting length plus `j`. -/
theorem stepAuxState_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (j : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((stepAuxState j q v S).2 k).length ≤ (S k).length + j := by
  induction j generalizing q v S with
  | zero => simp [stepAuxState]
  | succ j ih =>
    cases q with
    | push k' f q =>
      simp only [stepAuxState]
      have h := ih q v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_cons] at h
        omega
      · simp only [Function.update_of_ne hk] at h
        omega
    | peek k' f q =>
      simp only [stepAuxState]
      have h := ih q (f v (S k').head?) S
      omega
    | pop k' f q =>
      simp only [stepAuxState]
      have h := ih q (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_tail] at h
        omega
      · simp only [Function.update_of_ne hk] at h
        omega
    | load f q =>
      simp only [stepAuxState]
      have h := ih q (f v) S
      omega
    | branch p q₁ q₂ =>
      simp only [stepAuxState]
      cases p v
      · simp; have h := ih q₂ v S; omega
      · simp; have h := ih q₁ v S; omega
    | goto _ => simp [stepAuxState]
    | halt => simp [stepAuxState]

/-- Saturation of `stepAuxState`: once `j ≥ stmtOpsCount q v S`, `stepAuxState` is constant
and agrees with `TM2.stepAux`. -/
theorem stepAuxState_saturate {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (j : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (hj : stmtOpsCount q v S ≤ j) :
    stepAuxState j q v S = stepAuxState (stmtOpsCount q v S) q v S := by
  induction q generalizing j v S with
  | push k f q ih =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j =>
      simp only [stmtOpsCount] at hj ⊢
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState]
      exact ih j v (Function.update S k (f v :: S k)) (by omega)
  | peek k f q ih =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j =>
      simp only [stmtOpsCount] at hj ⊢
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState]
      exact ih j (f v (S k).head?) S (by omega)
  | pop k f q ih =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j =>
      simp only [stmtOpsCount] at hj ⊢
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState]
      exact ih j (f v (S k).head?) (Function.update S k (S k).tail) (by omega)
  | load f q ih =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j =>
      simp only [stmtOpsCount] at hj ⊢
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState]
      exact ih j (f v) S (by omega)
  | branch p q₁ q₂ ih₁ ih₂ =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j =>
      simp only [stmtOpsCount] at hj ⊢
      cases hp : p v
      · simp only [hp, cond_false] at hj ⊢
        rw [Nat.add_comm 1 _]
        simp only [stepAuxState, hp, cond_false]
        exact ih₂ j v S (by omega)
      · simp only [hp, cond_true] at hj ⊢
        rw [Nat.add_comm 1 _]
        simp only [stepAuxState, hp, cond_true]
        exact ih₁ j v S (by omega)
  | goto _ =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j => simp [stmtOpsCount, stepAuxState]
  | halt =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j => simp [stmtOpsCount, stepAuxState]

/-- At `stmtOpsCount q v S`, `stepAuxState` agrees with `(TM2.stepAux q v S).var` and `.stk`. -/
theorem stepAuxState_eq_stepAux {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAuxState (stmtOpsCount q v S) q v S =
      ((TM2.stepAux q v S).var, (TM2.stepAux q v S).stk) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _]
    simp only [stepAuxState]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _]
    simp only [stepAuxState]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _]
    simp only [stepAuxState]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _]
    simp only [stepAuxState]
    exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [stmtOpsCount, TM2.stepAux]
    cases hp : p v
    · simp only [hp, cond_false]
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState, hp, cond_false]
      exact ih₂ v S
    · simp only [hp, cond_true]
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState, hp, cond_true]
      exact ih₁ v S
  | goto _ => simp [stmtOpsCount, stepAuxState, TM2.stepAux]
  | halt => simp [stmtOpsCount, stepAuxState, TM2.stepAux]

/-- Number of one-hot Boolean wires needed to encode a `FinTM2` configuration with stack
window `W`: `Option Λ` + `σ` + `∑ k, W * |Option (Γ k)|`. -/
def cfgBitCount (tm : FinTM2) [∀ k, Fintype (tm.Γ k)] (W : ℕ) : ℕ :=
  letI := tm.ΛFin
  letI := tm.σFin
  letI := tm.kFin
  Fintype.card (Option tm.Λ) + Fintype.card tm.σ +
    ∑ k : tm.K, W * Fintype.card (Option (tm.Γ k))

/-- Self-contained 3-gate circuit decoding input bit `pos : Fin n` into `Option Bool` one-hot:
wire `0` is `inp pos` (`some true`), wire `1` is `!(inp pos)` (`some false`),
and wire `2` is `false` (blank `none`). -/
def inputBitDecoder {n : ℕ} (pos : Fin n) : Circuit n 3 :=
  .cons (.const false) (.cons (.not ⟨0, by omega⟩) (.cons (.input pos) .nil))

/-- `inputBitDecoder pos` evaluates wire `0` to `inp pos`, wire `1` to `!(inp pos)`,
and wire `2` to `false`. -/
theorem evalWires_inputBitDecoder {n : ℕ} (pos : Fin n) (inp : Fin n → Bool) :
    (inputBitDecoder pos).evalWires inp ⟨0, by omega⟩ = inp pos ∧
    (inputBitDecoder pos).evalWires inp ⟨1, by omega⟩ = !(inp pos) ∧
    (inputBitDecoder pos).evalWires inp ⟨2, by omega⟩ = false := by
  simp [inputBitDecoder, Circuit.evalWires, Gate.eval, Fin.snoc]

/-- Initial label one-hot circuit: `some tm.main` is `true`, all other `Option tm.Λ` are `false`. -/
noncomputable def initLabelCircuit (tm : FinTM2) (n : ℕ) :
    Circuit n (@Fintype.card (Option tm.Λ) (letI := tm.ΛFin; inferInstance)) :=
  letI := tm.ΛFin
  letI := Classical.propDecidable
  Circuit.ofFn fun i =>
    Gate.const (decide ((Fintype.equivFin (Option tm.Λ)).symm i = some tm.main))

/-- Initial state-variable one-hot circuit: `tm.initialState` is `true`, all others are `false`. -/
noncomputable def initVarCircuit (tm : FinTM2) (n : ℕ) :
    Circuit n (@Fintype.card tm.σ (letI := tm.σFin; inferInstance)) :=
  letI := tm.σFin
  letI := Classical.propDecidable
  Circuit.ofFn fun i =>
    Gate.const (decide ((Fintype.equivFin tm.σ).symm i = tm.initialState))

/-- Blank cell one-hot circuit: `none` is `true`, all `some _` are `false`. -/
noncomputable def blankCellCircuit (α : Type*) [Fintype α] (n : ℕ) :
    Circuit n (Fintype.card (Option α)) :=
  letI := Classical.propDecidable
  Circuit.ofFn fun i =>
    Gate.const (decide ((Fintype.equivFin (Option α)).symm i = none))

theorem evalWires_initLabelCircuit (tm : FinTM2) (n : ℕ) (inp : Fin n → Bool)
    (i : Fin (@Fintype.card (Option tm.Λ) (letI := tm.ΛFin; inferInstance))) :
    letI := tm.ΛFin
    letI := Classical.propDecidable
    (initLabelCircuit tm n).evalWires inp i =
      decide ((Fintype.equivFin (Option tm.Λ)).symm i = some tm.main) := by
  simp only [initLabelCircuit]
  rw [Circuit.evalWires_ofFn]
  rfl

theorem evalWires_initVarCircuit (tm : FinTM2) (n : ℕ) (inp : Fin n → Bool)
    (i : Fin (@Fintype.card tm.σ (letI := tm.σFin; inferInstance))) :
    letI := tm.σFin
    letI := Classical.propDecidable
    (initVarCircuit tm n).evalWires inp i =
      decide ((Fintype.equivFin tm.σ).symm i = tm.initialState) := by
  simp only [initVarCircuit]
  rw [Circuit.evalWires_ofFn]
  rfl

theorem evalWires_blankCellCircuit (α : Type*) [Fintype α] (n : ℕ) (inp : Fin n → Bool)
    (i : Fin (Fintype.card (Option α))) :
    letI := Classical.propDecidable
    (blankCellCircuit α n).evalWires inp i =
      decide ((Fintype.equivFin (Option α)).symm i = none) := by
  simp only [blankCellCircuit]
  rw [Circuit.evalWires_ofFn]
  rfl

/-- Initial cell circuit at `(k, pos)`: `inputBitDecoder` when `k = tm.k₀` and `pos < n`,
otherwise `blankCellCircuit`. -/
noncomputable def initCellCircuit (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]
    (inputAlpha : tm.Γ tm.k₀ ≃ Bool) (n W : ℕ) (k : tm.K) (pos : Fin W) :
    Circuit n (Fintype.card (Option (tm.Γ k))) :=
  let _ := tm.kDecidableEq
  if hk : k = tm.k₀ then
    if hpos : pos.1 < n then
      have hcard : 3 = Fintype.card (Option (tm.Γ k)) := by
        subst hk
        have e : Option (tm.Γ tm.k₀) ≃ Option Bool := Equiv.optionCongr inputAlpha
        rw [Fintype.card_congr e]
        decide
      hcard ▸ inputBitDecoder ⟨pos.1, hpos⟩
    else
      blankCellCircuit (tm.Γ k) n
  else
    blankCellCircuit (tm.Γ k) n

/-- Initial stack circuit for stack `k`, folding `initCellCircuit` over `pos : Fin W`. -/
noncomputable def initStackCircuit (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]
    (inputAlpha : tm.Γ tm.k₀ ≃ Bool) (n W : ℕ) (k : tm.K) :
    Circuit n (W * Fintype.card (Option (tm.Γ k))) :=
  match W with
  | 0 => (Nat.zero_mul _).symm ▸ .nil
  | W' + 1 =>
    let rest := initStackCircuit tm inputAlpha n W' k
    let cell := initCellCircuit tm inputAlpha n (W' + 1) k ⟨W', Nat.lt_succ_self W'⟩
    have hmul : W' * Fintype.card (Option (tm.Γ k)) + Fintype.card (Option (tm.Γ k)) =
        (W' + 1) * Fintype.card (Option (tm.Γ k)) := by ring
    hmul ▸ rest.append cell

/-- Prefix sum of stack wire counts over `Fin (Fintype.card tm.K)`. -/
noncomputable def stackPrefixSum (tm : FinTM2) [∀ k, Fintype (tm.Γ k)] (W : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    letI := tm.kFin
    stackPrefixSum tm W m +
      if hm : m < Fintype.card tm.K then
        W * Fintype.card (Option (tm.Γ ((Fintype.equivFin tm.K).symm ⟨m, hm⟩)))
      else 0

/-- Initial circuit for the first `m` stacks. -/
noncomputable def initStacksPrefix (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]
    (inputAlpha : tm.Γ tm.k₀ ≃ Bool) (n W : ℕ) :
    (m : ℕ) → Circuit n (stackPrefixSum tm W m)
  | 0 => .nil
  | m + 1 =>
    letI := tm.kFin
    let rest := initStacksPrefix tm inputAlpha n W m
    if hm : m < Fintype.card tm.K then
      let k := (Fintype.equivFin tm.K).symm ⟨m, hm⟩
      let stkC := initStackCircuit tm inputAlpha n W k
      have h : stackPrefixSum tm W m + W * Fintype.card (Option (tm.Γ k)) =
          stackPrefixSum tm W (m + 1) := by
        simp [stackPrefixSum, hm, k]
      h ▸ rest.append stkC
    else
      have h : stackPrefixSum tm W m = stackPrefixSum tm W (m + 1) := by
        simp [stackPrefixSum, hm]
      h ▸ rest

/-- Complete initial configuration circuit of size `cfgBitCount tm W` (up to `Finset.sum`
vs `stackPrefixSum` equality). -/
noncomputable def initLayerCircuit (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]
    (inputAlpha : tm.Γ tm.k₀ ≃ Bool) (n W : ℕ) :
    Circuit n (@Fintype.card (Option tm.Λ) (letI := tm.ΛFin; inferInstance) +
      (@Fintype.card tm.σ (letI := tm.σFin; inferInstance) +
        stackPrefixSum tm W (letI := tm.kFin; Fintype.card tm.K))) :=
  letI := tm.kFin
  (initLabelCircuit tm n).append
    ((initVarCircuit tm n).append (initStacksPrefix tm inputAlpha n W (Fintype.card tm.K)))

/-- Append a single `Gate.and` of two existing wires `a b : Fin m` onto `c : Circuit n m`. -/
def Circuit.appendAnd {n m : ℕ} (c : Circuit n m) (a b : Fin m) : Circuit n (m + 1) :=
  .cons (.and a b) c

/-- Append a single `Gate.or` of two existing wires `a b : Fin m` onto `c : Circuit n m`. -/
def Circuit.appendOr {n m : ℕ} (c : Circuit n m) (a b : Fin m) : Circuit n (m + 1) :=
  .cons (.or a b) c

/-- Append a `Gate.const b` onto `c : Circuit n m`. -/
def Circuit.appendConst {n m : ℕ} (c : Circuit n m) (b : Bool) : Circuit n (m + 1) :=
  .cons (.const b) c

theorem Circuit.evalWires_appendAnd {n m : ℕ} (c : Circuit n m) (a b : Fin m)
    (inp : Fin n → Bool) :
    (c.appendAnd a b).evalWires inp ⟨m, Nat.lt_succ_self m⟩ =
      (c.evalWires inp a && c.evalWires inp b) := by
  simp [Circuit.appendAnd, Circuit.evalWires, Gate.eval]
  erw [Fin.snoc_last]

theorem Circuit.evalWires_appendOr {n m : ℕ} (c : Circuit n m) (a b : Fin m)
    (inp : Fin n → Bool) :
    (c.appendOr a b).evalWires inp ⟨m, Nat.lt_succ_self m⟩ =
      (c.evalWires inp a || c.evalWires inp b) := by
  simp [Circuit.appendOr, Circuit.evalWires, Gate.eval]
  erw [Fin.snoc_last]

theorem Circuit.evalWires_appendConst {n m : ℕ} (c : Circuit n m) (b : Bool)
    (inp : Fin n → Bool) :
    (c.appendConst b).evalWires inp ⟨m, Nat.lt_succ_self m⟩ = b := by
  simp [Circuit.appendConst, Circuit.evalWires, Gate.eval]
  erw [Fin.snoc_last]

/-- `stackPrefixSum tm W m` equals the `Finset.sum` over the first `m` stacks. -/
theorem stackPrefixSum_eq_sum (tm : FinTM2) [∀ k, Fintype (tm.Γ k)] (W : ℕ) :
    letI := tm.kFin
    stackPrefixSum tm W (Fintype.card tm.K) =
      ∑ k : tm.K, W * Fintype.card (Option (tm.Γ k)) := by
  let _ := tm.kFin
  have hrange : ∀ m ≤ Fintype.card tm.K,
      stackPrefixSum tm W m =
        ∑ i ∈ Finset.range m,
          if hi : i < Fintype.card tm.K then
            W * Fintype.card (Option (tm.Γ ((Fintype.equivFin tm.K).symm ⟨i, hi⟩)))
          else 0 := by
    intro m hm
    induction m with
    | zero => simp [stackPrefixSum]
    | succ m ih =>
      rw [stackPrefixSum, Finset.sum_range_succ, ih (Nat.le_of_lt hm)]
  rw [hrange _ (le_refl _)]
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    if hi : i < Fintype.card tm.K then
      W * Fintype.card (Option (tm.Γ ((Fintype.equivFin tm.K).symm ⟨i, hi⟩)))
    else 0)]
  rw [← Equiv.sum_comp (Fintype.equivFin tm.K).symm
    (fun k => W * Fintype.card (Option (tm.Γ k)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

/-- Total width bound on the input and output stacks after `t` padded steps. -/
theorem finTM2_width_le (tm : FinTM2) (t : ℕ) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    ((finTM2StepN tm t c).stk tm.k₀).length + ((finTM2StepN tm t c).stk tm.k₁).length ≤
      (c.stk tm.k₀).length + (c.stk tm.k₁).length + 2 * t * finTM2MaxPush tm := by
  have h0 := finTM2_steps_stk_length_le tm t c tm.k₀
  have h1 := finTM2_steps_stk_length_le tm t c tm.k₁
  rw [Nat.mul_assoc]
  omega

/-- If the `Option`-iterated `TM2.step` reaches `some c'` in `t` steps, then `finTM2StepN`
reaches `c'` in `t` steps. -/
theorem finTM2StepN_eq_of_iterate (tm : FinTM2) (t : ℕ) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : (flip Option.bind (TM2.step tm.m))^[t] (some c) = some c') :
    finTM2StepN tm t c = c' := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    simp only [flip, Option.bind_some] at h
    cases hstep : TM2.step tm.m c with
    | none =>
      rw [hstep] at h
      have hnone : ∀ n, (flip Option.bind (TM2.step tm.m))^[n] none = none := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply, flip, Option.bind_none, ihn]
      rw [hnone] at h
      cases h
    | some c₁ =>
      rw [hstep] at h
      simp only [finTM2StepN, finTM2Step, hstep, Option.getD_some]
      exact ih c₁ h

/-- `haltList` is a fixed point of `finTM2StepN`. -/
theorem finTM2StepN_haltList (tm : FinTM2) (t : ℕ) (out : List (tm.Γ tm.k₁)) :
    finTM2StepN tm t (haltList tm out) = haltList tm out := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [finTM2StepN, finTM2Step, haltList, TM2.step, Option.getD]
    exact ih

/-- Additive law for `finTM2StepN`. -/
theorem finTM2StepN_add (tm : FinTM2) (a b : ℕ) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    finTM2StepN tm (a + b) c = finTM2StepN tm b (finTM2StepN tm a c) := by
  induction a generalizing c with
  | zero => simp [finTM2StepN]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [finTM2StepN]
    exact ih (finTM2Step tm c)

/-- Bridge from `TM2OutputsInTime` to `finTM2StepN`: if `tm` outputs `out` within `m` steps,
then the padded run at time `m` is `haltList tm out`. -/
theorem finTM2StepN_of_outputsInTime (tm : FinTM2) (l : List (tm.Γ tm.k₀))
    (out : List (tm.Γ tm.k₁)) (m : ℕ) (h : TM2OutputsInTime tm l (some out) m) :
    finTM2StepN tm m (initList tm l) = haltList tm out := by
  rcases h with ⟨⟨steps, hiter⟩, hle⟩
  have h1 := finTM2StepN_eq_of_iterate tm steps (initList tm l) (haltList tm out) hiter
  have hadd : steps + (m - steps) = m := Nat.add_sub_of_le hle
  rw [← hadd]
  erw [finTM2StepN_add, h1, finTM2StepN_haltList]

/-- Width bound from `initList tm l` (safe whether `tm.k₀ = tm.k₁` or `tm.k₀ ≠ tm.k₁`). -/
theorem finTM2_width_le_initList (tm : FinTM2) (t : ℕ) (l : List (tm.Γ tm.k₀)) :
    ((finTM2StepN tm t (initList tm l)).stk tm.k₀).length +
      ((finTM2StepN tm t (initList tm l)).stk tm.k₁).length ≤
      2 * l.length + 2 * t * finTM2MaxPush tm := by
  have hw := finTM2_width_le tm t (initList tm l)
  have hk₀ : ((initList tm l).stk tm.k₀).length = l.length := by
    simp [initList]
  have hk₁ : ((initList tm l).stk tm.k₁).length ≤ l.length := by
    by_cases h : tm.k₁ = tm.k₀
    · simp [initList, h]
      have hlen : ∀ {α β : Type} (heq : α = β) (x : List α),
          (cast (congrArg List heq) x).length = x.length := by
        rintro α _ rfl x; rfl
      rw [hlen (congrArg tm.Γ h.symm)]
    · simp [initList, h]
  omega

/-- Total width bound across all stacks `k : tm.K` from `initList tm l`:
`∑ k, (stk k).length ≤ l.length + Fintype.card tm.K * t * finTM2MaxPush tm`. -/
theorem finTM2_total_width_le_initList (tm : FinTM2) (t : ℕ) (l : List (tm.Γ tm.k₀)) :
    letI := tm.kFin
    ∑ k : tm.K, ((finTM2StepN tm t (initList tm l)).stk k).length ≤
      l.length + Fintype.card tm.K * t * finTM2MaxPush tm := by
  let _ := tm.kFin
  have hsum : ∑ k : tm.K, ((finTM2StepN tm t (initList tm l)).stk k).length ≤
      ∑ k : tm.K, (((initList tm l).stk k).length + t * finTM2MaxPush tm) :=
    Finset.sum_le_sum fun k _ => finTM2_steps_stk_length_le tm t (initList tm l) k
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hinit : ∑ k : tm.K, ((initList tm l).stk k).length = l.length := by
    rw [Finset.sum_eq_single tm.k₀]
    · simp [initList]
    · intro k _ hk
      simp [initList, hk]
    · intro hk
      exact absurd (Finset.mem_univ tm.k₀) hk
  rw [hinit] at hsum
  rw [Nat.mul_assoc]
  exact hsum

end PostMillenniumProblems.Complexity
