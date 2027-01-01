/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# H54 Transfer-Matrix DP (Algorithm 2, Problem 19)

Encodes the 54-vertex, 130-edge graph `H54` (path `0..50` with 3 hubs `A, B, C`)
and Algorithm 2's 52-state dynamic program over set partitions of `{A, B, C, u, v}`.
-/

namespace PostMillenniumProblems.Combinatorics.H54DP

/-- Number of path vertices in `H54` (`0..50`). -/
def N : ℕ := 51

/-- Spoke indicator for hub `A`: `[0, 9] ∪ [26, 35]`. -/
def hasSpokeA (i : ℕ) : Bool := (i ≤ 9) || (26 ≤ i && i ≤ 35)

/-- Spoke indicator for hub `B`: `[16, 45]`. -/
def hasSpokeB (i : ℕ) : Bool := 16 ≤ i && i ≤ 45

/-- Spoke indicator for hub `C`: `[0, 19] ∪ [41, 50]`. -/
def hasSpokeC (i : ℕ) : Bool := (i ≤ 19) || (41 ≤ i && i ≤ 50)

/-- Number of spokes from hub `h` (`0=A, 1=B, 2=C`) to `[s, t]`. -/
def spokeCount (h s t : ℕ) : ℕ :=
  let pred := match h with
    | 0 => hasSpokeA
    | 1 => hasSpokeB
    | _ => hasSpokeC
  (List.range (t + 1 - s)).countP (fun k => pred (s + k))

/-- Total edges in `H54`: 50 path edges + 80 spokes = 130. -/
theorem h54_edge_count :
    (N - 1) + spokeCount 0 0 (N - 1) + spokeCount 1 0 (N - 1) + spokeCount 2 0 (N - 1) = 130 := by
  decide

/-- Canonical restricted growth string (RGS) for a partition of `Fin 5`
(`0 = A, 1 = B, 2 = C, 3 = u, 4 = v`), encoded as `List ℕ` of length 5. -/
abbrev RGS := List ℕ

/-- Normalize a 5-element label list into a canonical RGS. -/
def normalizeRGS (xs : List ℕ) : RGS :=
  let rec go (rem : List ℕ) (mp : List (ℕ × ℕ)) (nxt : ℕ) : RGS :=
    match rem with
    | [] => []
    | x :: rest =>
      match mp.find? (fun p => p.1 == x) with
      | some (_, v) => v :: go rest mp nxt
      | none => nxt :: go rest ((x, nxt) :: mp) (nxt + 1)
  go xs [] 0

/-- All 52 canonical set partitions of `{0, 1, 2, 3, 4}`. -/
def allPartitions : Array RGS := Id.run do
  let mut out : Array RGS := #[]
  for a in [0] do
    for b in List.range 2 do
      for c in List.range 3 do
        for d in List.range 4 do
          for e in List.range 5 do
            let xs := [a, b, c, d, e]
            if normalizeRGS xs == xs then
              out := out.push xs
  return out

theorem bell5_eq_52 : allPartitions.size = 52 := by decide

/-- Join of two partitions on `Fin 5` via 5-step label propagation. -/
def joinRGS (p1 p2 : RGS) : RGS := Id.run do
  let mut lbl := #[0, 1, 2, 3, 4]
  for _ in List.range 5 do
    for i in List.range 5 do
      for j in List.range 5 do
        if (p1[i]! == p1[j]!) || (p2[i]! == p2[j]!) then
          let li := lbl[i]!
          let lj := lbl[j]!
          let m := min li lj
          if li != lj then
            lbl := lbl.map (fun v => if v == li || v == lj then m else v)
  return normalizeRGS lbl.toList

/-- Single-block partition `B(M, s, t)` where `M : ℕ` is a 3-bit mask for `{A, B, C}`,
with `u` (`3`) included iff `s == 0` and `v` (`4`) included iff `t == N - 1`. -/
def blockRGS (mask s t : ℕ) : RGS :=
  let inBlock := fun idx : ℕ =>
    match idx with
    | 0 => (mask &&& 1) != 0
    | 1 => (mask &&& 2) != 0
    | 2 => (mask &&& 4) != 0
    | 3 => s == 0
    | _ => t == N - 1
  normalizeRGS ((List.range 5).map (fun i => if inBlock i then 0 else i + 1))

/-- Precomputed `join` index table: `joinIdx[i][j]` is the index in `allPartitions` of
`joinRGS allPartitions[i] allPartitions[j]`. -/
def joinTable : Array (Array ℕ) :=
  allPartitions.map fun p1 =>
    allPartitions.map fun p2 =>
      let j := joinRGS p1 p2
      (allPartitions.findIdx? (· == j)).getD 0

/-- Algorithm 2 DP at `a = c = 1, b = 2`: returns `D_{N-1}` as an array of 52 `ℕ`s. -/
def runAlg2 : Array ℕ := Id.run do
  let nP := allPartitions.size
  let mut dp : Array (Array ℕ) := #[]
  -- D_{-1} is unit mass on the discrete partition [0,1,2,3,4]
  let discIdx := (allPartitions.findIdx? (· == [0, 1, 2, 3, 4])).getD 0
  let mut init : Array ℕ := Array.replicate nP 0
  init := init.set! discIdx 1
  for t in List.range N do
    let mut dt : Array ℕ := Array.replicate nP 0
    for s in List.range (t + 1) do
      let prev := if s == 0 then init else dp[s - 1]!
      for mask in List.range 8 do
        let mut hubWt := 1
        for h in List.range 3 do
          let d := spokeCount h s t
          if (mask &&& (1 <<< h)) != 0 then
            hubWt := hubWt * (2 ^ d - 1)
        let bRGS := blockRGS mask s t
        let bIdx := (allPartitions.findIdx? (· == bRGS)).getD 0
        for rIdx in List.range nP do
          let w := prev[rIdx]!
          if w != 0 then
            let jIdx := (joinTable.getD rIdx #[]).getD bIdx 0
            dt := dt.set! jIdx (dt.getD jIdx 0 + hubWt * w)
    dp := dp.push dt
  return dp[N - 1]!

#eval runAlg2.foldl (· + ·) 0 == 2 ^ 130

/-- Check whether `u⁺` (`3`) is connected to `v⁺` (`4`, if `targetIsPlus`) or `v⁻` (`6`,
if `!targetIsPlus`) in the 7-element glued partition `π⁺ ⊔_T π⁻`
(`0=A, 1=B, 2=C, 3=u⁺, 4=v⁺, 5=u⁻, 6=v⁻`). -/
def glueConnected (p1 p2 : RGS) (targetIsPlus : Bool) : Bool := Id.run do
  let mut lbl := #[0, 1, 2, 3, 4, 5, 6]
  let map2 : ℕ → ℕ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | _ => 6
  for _ in List.range 7 do
    for i in List.range 5 do
      for j in List.range 5 do
        if p1[i]! == p1[j]! then
          let li := lbl[i]!
          let lj := lbl[j]!
          if li != lj then
            let m := min li lj
            lbl := lbl.map (fun v => if v == li || v == lj then m else v)
        if p2[i]! == p2[j]! then
          let li := lbl[map2 i]!
          let lj := lbl[map2 j]!
          if li != lj then
            let m := min li lj
            lbl := lbl.map (fun v => if v == li || v == lj then m else v)
  let target := if targetIsPlus then 4 else 6
  return lbl[3]! == lbl[target]!

/-- Compute `(N⁺, N⁻)` for `H54` at `a = c = 1, b = 2`. -/
def h54GapCounts : ℕ × ℕ := Id.run do
  let d := runAlg2
  let nP := allPartitions.size
  let mut nPlus := 0
  let mut nMinus := 0
  for i in List.range nP do
    let wi := d.getD i 0
    if wi != 0 then
      let p1 := allPartitions.getD i []
      for j in List.range nP do
        let wj := d.getD j 0
        if wj != 0 then
          let p2 := allPartitions.getD j []
          let w := wi * wj
          if glueConnected p1 p2 true then
            nPlus := nPlus + w
          if glueConnected p1 p2 false then
            nMinus := nMinus + w
  return (nPlus, nMinus)

#eval let (np, nm) := h54GapCounts
      ((np : ℤ) - (nm : ℤ)) == -44048346544912417043202761606423595644343

end PostMillenniumProblems.Combinatorics.H54DP
