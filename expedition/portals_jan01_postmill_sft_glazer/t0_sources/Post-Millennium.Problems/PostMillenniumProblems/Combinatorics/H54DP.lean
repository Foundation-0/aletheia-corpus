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
and Algorithm 2's 52-state dynamic program over set partitions of `{A, B, C, u, v}`,
specialized to `a = c = 1, b = 2` (`p = 1/2`), using pure `List ℕ` for kernel reduction.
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
def allPartitions : List RGS :=
  (List.range 2).flatMap fun b =>
  (List.range 3).flatMap fun c =>
  (List.range 4).flatMap fun d =>
  (List.range 5).filterMap fun e =>
    let xs := [0, b, c, d, e]
    if normalizeRGS xs == xs then some xs else none

theorem bell5_eq_52 : allPartitions.length = 52 := by decide

/-- Helper: replace `x` at index `idx` in a `List ℕ` by `f x`. -/
def listAddAt (xs : List ℕ) (idx delta : ℕ) : List ℕ :=
  match xs, idx with
  | [], _ => []
  | x :: rest, 0 => (x + delta) :: rest
  | x :: rest, k + 1 => x :: listAddAt rest k delta

/-- Join of two partitions on `Fin 5` via 5-step label propagation. -/
def joinRGS (p1 p2 : RGS) : RGS :=
  let step (lbl : List ℕ) : List ℕ :=
    (List.range 5).foldl (fun lbl i =>
      (List.range 5).foldl (fun lbl j =>
        if (p1.getD i 0 == p1.getD j 0) || (p2.getD i 0 == p2.getD j 0) then
          let li := lbl.getD i 0
          let lj := lbl.getD j 0
          let m := min li lj
          if li != lj then lbl.map (fun v => if v == li || v == lj then m else v) else lbl
        else lbl) lbl) lbl
  normalizeRGS (step (step (step (step (step [0, 1, 2, 3, 4])))))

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

/-- Precomputed `join` index table: `joinTable[i][j]` is the index in `allPartitions`. -/
def joinTable : List (List ℕ) :=
  allPartitions.map fun p1 =>
    allPartitions.map fun p2 =>
      let j := joinRGS p1 p2
      (allPartitions.findIdx? (· == j)).getD 0

/-- Initial distribution `D_{-1}`: unit mass on `[0, 1, 2, 3, 4]`. -/
def initDP : List ℕ :=
  let discIdx := (allPartitions.findIdx? (· == [0, 1, 2, 3, 4])).getD 0
  (List.range 52).map (fun i => if i == discIdx then 1 else 0)

/-- Compute `D_t` from `[D_0, ..., D_{t-1}]` at `a = c = 1, b = 2`. -/
def stepColumn (t : ℕ) (dp : List (List ℕ)) : List ℕ :=
  let zeros := List.replicate 52 0
  (List.range (t + 1)).foldl (fun dt s =>
    let prev := if s == 0 then initDP else dp.getD (s - 1) zeros
    (List.range 8).foldl (fun dt mask =>
      let hubWt := (List.range 3).foldl (fun acc h =>
        if (mask &&& (1 <<< h)) != 0 then acc * (2 ^ spokeCount h s t - 1) else acc) 1
      let bRGS := blockRGS mask s t
      let bIdx := (allPartitions.findIdx? (· == bRGS)).getD 0
      (List.range 52).foldl (fun dt rIdx =>
        let w := prev.getD rIdx 0
        if w != 0 then
          let jIdx := (joinTable.getD rIdx []).getD bIdx 0
          listAddAt dt jIdx (hubWt * w)
        else dt) dt) dt) zeros

/-- Run all `N = 51` columns of Algorithm 2 at `a = c = 1, b = 2`, returning `D_{N-1}`. -/
def runAlg2 : List ℕ :=
  let dp := (List.range N).foldl (fun dp t => dp ++ [stepColumn t dp]) []
  dp.getD (N - 1) []

#guard runAlg2.foldl (· + ·) 0 == 2 ^ 130

/-- Check whether `u⁺` (`3`) is connected to `v⁺` (`4`, if `targetIsPlus`) or `v⁻` (`6`,
if `!targetIsPlus`) in the 7-element glued partition `π⁺ ⊔_T π⁻`
(`0=A, 1=B, 2=C, 3=u⁺, 4=v⁺, 5=u⁻, 6=v⁻`). -/
def glueConnected (p1 p2 : RGS) (targetIsPlus : Bool) : Bool :=
  let map2 : ℕ → ℕ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | _ => 6
  let step (lbl : List ℕ) : List ℕ :=
    (List.range 5).foldl (fun lbl i =>
      (List.range 5).foldl (fun lbl j =>
        let lbl :=
          if p1.getD i 0 == p1.getD j 0 then
            let li := lbl.getD i 0
            let lj := lbl.getD j 0
            if li != lj then
              let m := min li lj
              lbl.map (fun v => if v == li || v == lj then m else v)
            else lbl
          else lbl
        if p2.getD i 0 == p2.getD j 0 then
          let li := lbl.getD (map2 i) 0
          let lj := lbl.getD (map2 j) 0
          if li != lj then
            let m := min li lj
            lbl.map (fun v => if v == li || v == lj then m else v)
          else lbl
        else lbl) lbl) lbl
  let lbl := step (step (step (step (step (step (step [0, 1, 2, 3, 4, 5, 6]))))))
  let target := if targetIsPlus then 4 else 6
  lbl.getD 3 0 == lbl.getD target 0

/-- Compute `(N⁺, N⁻)` for `H54` at `a = c = 1, b = 2`. -/
def h54GapCounts : ℕ × ℕ :=
  let d := runAlg2
  let indexed := (List.range 52).zip (allPartitions.zip d)
  indexed.foldl (fun (np, nm) (_, p1, wi) =>
    if wi == 0 then (np, nm)
    else
      indexed.foldl (fun (np, nm) (_, p2, wj) =>
        if wj == 0 then (np, nm)
        else
          let w := wi * wj
          (if glueConnected p1 p2 true then np + w else np,
           if glueConnected p1 p2 false then nm + w else nm)) (np, nm)) (0, 0)

-- Kernel `decide` on `runAlg2 = literal` alone times out (>30s), so the bottleneck is the
-- 51-column DP recurrence rather than the 5,408 `glueConnected` calls. A full kernel
-- proof requires 51 per-column `decide` lemmas (`D_0`..`D_50`), a `glueConnected`
-- lookup table, and a composition step.
#guard h54GapCounts.2 == h54GapCounts.1 + 44048346544912417043202761606423595644343

end PostMillenniumProblems.Combinatorics.H54DP
