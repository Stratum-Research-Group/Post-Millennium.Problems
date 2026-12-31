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

/-- Each step of a `FinTM2` machine increases the length of any stack by at most `finTM2MaxPush tm`. -/
theorem finTM2_step_stk_length_le (tm : FinTM2) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (hstep : TM2.step tm.m c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + finTM2MaxPush tm := by
  let _ := tm.ΛFin
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [TM2.step] at hstep
  | some l =>
    simp only [TM2.step] at hstep
    injection hstep with hc'
    rw [← hc']
    have h1 := tm2_stepAux_stk_length_le (tm.m l) v S k
    have h2 : stmtMaxPush (tm.m l) ≤ finTM2MaxPush tm :=
      Finset.le_sup (f := fun l => stmtMaxPush (tm.m l)) (Finset.mem_univ l)
    dsimp at h1 ⊢
    omega

/-- Run `TM2.step tm.m` for `t` steps, returning `none` if it halts early. -/
def finTM2StepN (tm : FinTM2) : ℕ → TM2.Cfg tm.Γ tm.Λ tm.σ → Option (TM2.Cfg tm.Γ tm.Λ tm.σ)
  | 0, c => some c
  | t + 1, c => (TM2.step tm.m c).bind (finTM2StepN tm t)

/-- Cumulative stack-length bound: after `t` steps, every stack's length increases by at most
`t * finTM2MaxPush tm`. -/
theorem finTM2_steps_stk_length_le (tm : FinTM2) (t : ℕ) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (hsteps : finTM2StepN tm t c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + t * finTM2MaxPush tm := by
  induction t generalizing c with
  | zero =>
    simp only [finTM2StepN, Option.some.injEq] at hsteps
    subst hsteps
    simp
  | succ t ih =>
    simp only [finTM2StepN] at hsteps
    cases hstep : TM2.step tm.m c with
    | none => simp [hstep] at hsteps
    | some c₁ =>
      simp only [hstep, Option.bind_some] at hsteps
      have h1 := finTM2_step_stk_length_le tm c c₁ hstep k
      have h2 := ih c₁ hsteps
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

/-- Total width bound on the input and output stacks after `t` steps. -/
theorem finTM2_width_le (tm : FinTM2) (t : ℕ) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (hsteps : finTM2StepN tm t c = some c') :
    (c'.stk tm.k₀).length + (c'.stk tm.k₁).length ≤
      (c.stk tm.k₀).length + (c.stk tm.k₁).length + 2 * t * finTM2MaxPush tm := by
  have h0 := finTM2_steps_stk_length_le tm t c c' hsteps tm.k₀
  have h1 := finTM2_steps_stk_length_le tm t c c' hsteps tm.k₁
  rw [Nat.mul_assoc]
  omega

end PostMillenniumProblems.Complexity
