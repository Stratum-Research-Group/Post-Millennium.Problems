/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-!
# Lonely Runner Conjecture (Problem 10)

Formalizes `LonelyRunnerConjecture` with `k ≥ 1` moving runners (non-zero, distinct
integer speeds) and a stationary observer at `0`: there exists a single time `t : ℝ`
such that every moving runner is at circle distance at least `1 / (k + 1)` from `0`.
Proves (`sorry`-free):
1. `lonelyRunner_one`: the `k = 1` moving runner (2 total runners) case.
-/

namespace PostMillenniumProblems.Combinatorics

/-- **Lonely Runner Conjecture:** for `k ≥ 1` moving runners with distinct non-zero
integer speeds (and a stationary observer at `0`), there exists a single time `t` at which
every moving runner is at circle distance at least `1 / (k + 1)` from `0`. -/
def LonelyRunnerConjecture : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (v : Fin k → ℤ),
    (∀ i : Fin k, v i ≠ 0) → Function.Injective v →
    ∃ t : ℝ, ∀ i : Fin k, ∀ n : ℤ,
      (1 : ℝ) / (k + 1) ≤ |t * (v i : ℝ) - (n : ℝ)|

/-- The `k = 1` moving runner (2 total runners) case of the Lonely Runner Conjecture. -/
theorem lonelyRunner_one (v : Fin 1 → ℤ) (hv0 : ∀ i : Fin 1, v i ≠ 0) :
    ∃ t : ℝ, ∀ i : Fin 1, ∀ n : ℤ,
      (1 : ℝ) / ((1 : ℕ) + 1) ≤ |t * (v i : ℝ) - (n : ℝ)| := by
  refine ⟨1 / (2 * (v 0 : ℝ)), fun i n => ?_⟩
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  have hne : (v 0 : ℝ) ≠ 0 := by exact_mod_cast hv0 0
  have hmul : 1 / (2 * (v 0 : ℝ)) * (v 0 : ℝ) = 1 / 2 := by field_simp
  rw [hmul]
  norm_num
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma dist_ge_third_of_mem_Icc {x : ℝ} (h1 : 1 / 3 ≤ x) (h2 : x ≤ 2 / 3) (n : ℤ) :
    (1 : ℝ) / 3 ≤ |x - (n : ℝ)| := by
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma exists_dist_ge_third_in_interval {L R : ℝ} (hLR : 2 / 3 ≤ R - L) :
    ∃ x : ℝ, L ≤ x ∧ x ≤ R ∧ ∀ n : ℤ, (1 : ℝ) / 3 ≤ |x - (n : ℝ)| := by
  by_cases hL : ∀ n : ℤ, (1 : ℝ) / 3 ≤ |L - (n : ℝ)|
  · exact ⟨L, le_rfl, by linarith, hL⟩
  · push_neg at hL
    obtain ⟨m, hm⟩ := hL
    have hm1 : (m : ℝ) - 1 / 3 < L := by
      rcases abs_lt.mp hm with ⟨h1, _⟩; linarith
    have hm2 : L < (m : ℝ) + 1 / 3 := by
      rcases abs_lt.mp hm with ⟨_, h2⟩; linarith
    refine ⟨(m : ℝ) + 1 / 3, by linarith, by linarith, fun n => ?_⟩
    have h_eq : (m : ℝ) + 1 / 3 - (n : ℝ) = ((m - n : ℤ) : ℝ) + 1 / 3 := by
      push_cast; ring
    rw [h_eq]
    rcases le_or_gt (m - n) 0 with hmn | hmn
    · rcases eq_or_lt_of_le hmn with h0 | hlt
      · rw [h0]; simp
      · have : ((m - n : ℤ) : ℝ) ≤ -1 := by
          have : m - n ≤ -1 := by omega
          exact_mod_cast this
        rw [abs_of_nonpos (by linarith)]; linarith
    · have : (1 : ℝ) ≤ ((m - n : ℤ) : ℝ) := by exact_mod_cast hmn
      rw [abs_of_nonneg (by linarith)]; linarith

/-- The `k = 2` moving runners (3 total runners) case of the Lonely Runner Conjecture. -/
theorem lonelyRunner_two (v : Fin 2 → ℤ) (hv0 : ∀ i : Fin 2, v i ≠ 0) :
    ∃ t : ℝ, ∀ i : Fin 2, ∀ n : ℤ,
      (1 : ℝ) / ((2 : ℕ) + 1) ≤ |t * (v i : ℝ) - (n : ℝ)| := by
  have h_abs_sign : ∀ (t x : ℝ) (n : ℤ),
      |t * (-x) - (n : ℝ)| = |t * x - ((-n : ℤ) : ℝ)| := by
    intro t x n
    have h1 : t * (-x) - (n : ℝ) = -(t * x - ((-n : ℤ) : ℝ)) := by
      push_cast; ring
    rw [h1, abs_neg]
  have h_two_pos : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
      ∃ t : ℝ, (∀ n : ℤ, (1 : ℝ) / 3 ≤ |t * (a : ℝ) - (n : ℝ)|) ∧
               (∀ n : ℤ, (1 : ℝ) / 3 ≤ |t * (b : ℝ) - (n : ℝ)|) := by
    intro a b ha hb
    wlog hab : b ≤ a generalizing a b
    · obtain ⟨t, ht1, ht2⟩ := this b a hb ha (by omega)
      exact ⟨t, ht2, ht1⟩
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have habR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
    by_cases h2b : a ≤ 2 * b
    · have h2bR : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast h2b
      refine ⟨1 / ((a : ℝ) + (b : ℝ)), fun n => ?_, fun n => ?_⟩
      · apply dist_ge_third_of_mem_Icc
        · rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
        · rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
      · apply dist_ge_third_of_mem_Icc
        · rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
        · rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
    · have h2bR : 2 * (b : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 2 * b < a)
      have hLR : 2 / 3 ≤ (2 * (a : ℝ)) / (3 * (b : ℝ)) - (a : ℝ) / (3 * (b : ℝ)) := by
        have : (2 * (a : ℝ)) / (3 * (b : ℝ)) - (a : ℝ) / (3 * (b : ℝ)) = (a : ℝ) / (3 * (b : ℝ)) := by ring
        rw [this, le_div_iff₀ (by linarith)]
        linarith
      obtain ⟨x, hxL, hxR, hx⟩ := exists_dist_ge_third_in_interval hLR
      refine ⟨x / (a : ℝ), fun n => ?_, fun n => ?_⟩
      · have hmul : (x / (a : ℝ)) * (a : ℝ) = x := by field_simp
        rw [hmul]; exact hx n
      · apply dist_ge_third_of_mem_Icc
        · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          have : (a : ℝ) / (3 * (b : ℝ)) ≤ x := hxL
          rw [div_le_iff₀ (by linarith)] at this
          linarith
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          have : x ≤ 2 * (a : ℝ) / (3 * (b : ℝ)) := hxR
          rw [le_div_iff₀ (by linarith)] at this
          linarith
  obtain ⟨t, ht0, ht1⟩ := h_two_pos (v 0).natAbs (v 1).natAbs
    (Int.natAbs_pos.mpr (hv0 0)) (Int.natAbs_pos.mpr (hv0 1))
  refine ⟨t, fun i n => ?_⟩
  norm_num
  match i with
  | ⟨0, _⟩ =>
    change (1 : ℝ) / 3 ≤ |t * (v 0 : ℝ) - (n : ℝ)|
    rcases Int.natAbs_eq (v 0) with h | h
    · have h' : (v 0 : ℝ) = ((v 0).natAbs : ℝ) := by rw [h]; simp
      rw [h']; exact ht0 n
    · have h' : (v 0 : ℝ) = -((v 0).natAbs : ℝ) := by exact_mod_cast h
      rw [h', h_abs_sign]; exact ht0 (-n)
  | ⟨1, _⟩ =>
    change (1 : ℝ) / 3 ≤ |t * (v 1 : ℝ) - (n : ℝ)|
    rcases Int.natAbs_eq (v 1) with h | h
    · have h' : (v 1 : ℝ) = ((v 1).natAbs : ℝ) := by rw [h]; simp
      rw [h']; exact ht1 n
    · have h' : (v 1 : ℝ) = -((v 1).natAbs : ℝ) := by exact_mod_cast h
      rw [h', h_abs_sign]; exact ht1 (-n)

/-- Package a ratio with a possibly negative denominator as `p / q` with `q > 0`. -/
private lemma ratio_of_mul {t : ℝ} {p q : ℤ} (hq : q ≠ 0) (h : t * (q : ℝ) = (p : ℝ)) :
    ∃ p' q' : ℤ, 0 < q' ∧ (p' : ℝ) / (q' : ℝ) = t := by
  rcases lt_trichotomy q 0 with hlt | heq | hgt
  · have hq' : ((-q : ℤ)) ≠ 0 := by omega
    refine ⟨-p, -q, by omega, ?_⟩
    rw [div_eq_iff (by exact_mod_cast hq')]
    push_cast
    rw [mul_neg, h]
  · exact absurd heq hq
  · refine ⟨p, q, hgt, ?_⟩
    rw [div_eq_iff (by exact_mod_cast hq)]
    exact h.symm

/-- If `t * v` is at exact distance `1/(k+1)` from an integer, then `t` is rational. -/
private lemma rat_of_abs_eq {k : ℕ} {v : ℤ} (hv : v ≠ 0) {t : ℝ} {n : ℤ}
    (h : |t * (v : ℝ) - (n : ℝ)| = 1 / ((k : ℝ) + 1)) :
    ∃ p q : ℤ, 0 < q ∧ (p : ℝ) / (q : ℝ) = t := by
  have hk1 : ((k : ℤ) + 1) ≠ 0 := by omega
  have hq : ((k : ℤ) + 1) * v ≠ 0 := mul_ne_zero hk1 (by exact_mod_cast hv)
  have hcpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hmul : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by field_simp
  have key : ∀ s : ℝ, t * (v : ℝ) = (n : ℝ) + s → s = 1 / ((k : ℝ) + 1) →
      t * ((((k : ℤ) + 1) * v : ℤ) : ℝ) = ((((k : ℤ) + 1) * n + 1 : ℤ) : ℝ) := by
    intro s hs hs'
    subst hs'
    push_cast
    nlinarith [hs, hmul]
  have key2 : ∀ s : ℝ, t * (v : ℝ) = (n : ℝ) + s → s = -(1 / ((k : ℝ) + 1)) →
      t * ((((k : ℤ) + 1) * v : ℤ) : ℝ) = ((((k : ℤ) + 1) * n - 1 : ℤ) : ℝ) := by
    intro s hs hs'
    subst hs'
    push_cast
    nlinarith [hs, hmul]
  rcases (abs_eq hcpos.le).mp h with h | h
  · have hs : t * (v : ℝ) = (n : ℝ) + 1 / ((k : ℝ) + 1) := by linarith
    exact ratio_of_mul hq (key _ hs rfl)
  · have hs : t * (v : ℝ) = (n : ℝ) + -(1 / ((k : ℝ) + 1)) := by linarith
    exact ratio_of_mul hq (key2 _ hs rfl)

/-- If some real `t` witnesses the lonely-runner inequality for a fixed speed set, then some
rational `t` does. -/
theorem exists_rat_of_exists_real {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℤ) (hv : ∀ i, v i ≠ 0)
    (h : ∃ t : ℝ, ∀ (i : Fin k) (n : ℤ), 1 / ((k : ℝ) + 1) ≤ |t * (v i : ℝ) - (n : ℝ)|) :
    ∃ p q : ℤ, 0 < q ∧ ∀ (i : Fin k) (n : ℤ),
      1 / ((k : ℝ) + 1) ≤ |((p : ℝ) / (q : ℝ)) * (v i : ℝ) - (n : ℝ)| := by
  classical
  obtain ⟨t₀, ht₀⟩ := h
  by_cases hrat : ∃ p q : ℤ, 0 < q ∧ (p : ℝ) / (q : ℝ) = t₀
  · obtain ⟨p, q, hq, hpq⟩ := hrat
    exact ⟨p, q, hq, fun i n => by rw [hpq]; exact ht₀ i n⟩
  · push_neg at hrat
    have hstrict : ∀ (i : Fin k) (n : ℤ),
        1 / ((k : ℝ) + 1) < |t₀ * (v i : ℝ) - (n : ℝ)| := by
      intro i n
      rcases lt_or_eq_of_le (ht₀ i n) with hlt | heq
      · exact hlt
      · obtain ⟨p, q, hq, hpq⟩ := rat_of_abs_eq (hv i) heq.symm
        exact absurd hpq (hrat p q hq)
    have hex : ∀ i : Fin k, ∃ e : ℝ, 0 < e ∧
        ∀ n : ℤ, 1 / ((k : ℝ) + 1) + e ≤ |t₀ * (v i : ℝ) - (n : ℝ)| := by
      intro i
      refine ⟨|t₀ * (v i : ℝ) - ((round (t₀ * (v i : ℝ)) : ℤ) : ℝ)| - 1 / ((k : ℝ) + 1),
        by linarith [hstrict i (round (t₀ * (v i : ℝ)))], ?_⟩
      intro n
      have := round_le (t₀ * (v i : ℝ)) n
      linarith
    choose ε hεpos hεle using hex
    have hdex : ∀ i : Fin k, ∃ d : ℝ, 0 < d ∧ d * |(v i : ℝ)| ≤ ε i / 2 := by
      intro i
      refine ⟨ε i / (2 * (|(v i : ℝ)| + 1)), div_pos (hεpos i) (by positivity), ?_⟩
      have hε := hεpos i
      have habs : (0:ℝ) ≤ |(v i : ℝ)| := abs_nonneg _
      have hb : (0:ℝ) < 2 * (|(v i : ℝ)| + 1) := by positivity
      field_simp
      nlinarith
    choose d hdpos hdle using hdex
    set D : Finset ℝ := Finset.univ.image d with hDdef
    have hDne : D.Nonempty := ⟨d ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hDpos : ∀ x ∈ D, 0 < x := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hdpos i
    set δ : ℝ := D.min' hDne with hδdef
    have hδpos : 0 < δ := hDpos δ (Finset.min'_mem D hDne)
    have hδle : ∀ i : Fin k, δ ≤ d i := by
      intro i
      exact Finset.min'_le D (d i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t₀ - δ < t₀ + δ by linarith)
    have hrcast : ((r.num : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
      have h1 : ((r.num : ℝ) / (r.den : ℝ)) = ((r.num : ℚ) / (r.den : ℚ) : ℚ) := by
        push_cast; ring
      rw [h1, Rat.num_div_den]
    refine ⟨r.num, (r.den : ℤ), by exact_mod_cast r.pos, ?_⟩
    have hval : ((r.num : ℝ) / (((r.den : ℤ)) : ℝ)) = (r : ℝ) := by
      push_cast
      exact hrcast
    intro i n
    rw [hval]
    have hclose : |(r : ℝ) - t₀| < δ := by
      rw [abs_lt]; constructor <;> linarith
    have h2 : |(r : ℝ) - t₀| * |(v i : ℝ)| ≤ ε i / 2 := by
      have h1 := hδle i
      have h3 := hdle i
      have h4 : |(r : ℝ) - t₀| ≤ δ := le_of_lt hclose
      have h5 : (0:ℝ) ≤ |(v i : ℝ)| := abs_nonneg _
      nlinarith
    have htri : |t₀ * (v i : ℝ) - (n : ℝ)| ≤
        |(r : ℝ) * (v i : ℝ) - (n : ℝ)| + |((r : ℝ) - t₀) * (v i : ℝ)| := by
      have hA : t₀ * (v i : ℝ) - (n : ℝ) =
          ((r : ℝ) * (v i : ℝ) - (n : ℝ)) + (-(((r : ℝ) - t₀) * (v i : ℝ))) := by ring
      calc |t₀ * (v i : ℝ) - (n : ℝ)|
          = |((r : ℝ) * (v i : ℝ) - (n : ℝ)) + (-(((r : ℝ) - t₀) * (v i : ℝ)))| := by rw [hA]
        _ ≤ |(r : ℝ) * (v i : ℝ) - (n : ℝ)| + |((r : ℝ) - t₀) * (v i : ℝ)| := by
          have h := abs_add (((r : ℝ) * (v i : ℝ) - (n : ℝ)) + (-(((r : ℝ) - t₀) * (v i : ℝ))))
            (((r : ℝ) - t₀) * (v i : ℝ))
          simpa [add_comm, add_left_comm, add_assoc] using h
    rw [abs_mul] at htri
    have step : 1 / ((k : ℝ) + 1) + ε i / 2 ≤ |(r : ℝ) * (v i : ℝ) - (n : ℝ)| := by
      linarith [hεle i n, htri, h2]
    linarith [hεpos i, step]

end PostMillenniumProblems.Combinatorics
