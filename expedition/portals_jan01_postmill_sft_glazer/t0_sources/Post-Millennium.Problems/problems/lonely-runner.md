# Lonely Runner Conjecture

## Statement

For $k$ runners on a unit-length circular track starting at the same point with distinct constant speeds (one of whom is at rest, equivalently $k - 1$ moving runners), each runner is at some time at distance at least $1/k$ along the circle from every other runner.

## Why It Matters

Connects Diophantine approximation, view-obstruction problems, and chromatic numbers of distance graphs; proven up to $k = 8$ runners (Rosenfeld, October 2025) via a finite check under an explicit velocity bound.

## Current State

**Statement formalised** (`LonelyRunnerConjecture`, plus `lonelyRunner_one`, `lonelyRunner_two`, `exists_rat_of_exists_real`, `exists_rat_bounded`, `lonelyRunner_rational_cert`, `lonelyRunner_three_bounded`, and `lonelyRunner_seven_le_10`, all `sorry`-free). `exists_rat_bounded` shows a real witness yields one whose denominator divides `(k+1) * v i`, and `lonelyRunner_rational_cert` turns that into a checkable condition: for `t = p / q` it suffices that `q ≤ (k+1) * (p * v % q)` and `q ≤ (k+1) * (q - p * v % q)`, so a finite check for a given `k` needs only finitely many `(p, q)` pairs. `lonelyRunner_three_bounded` runs that check at `k = 3` for `1 ≤ v i ≤ 4` with `q = 12` (an instance inside the range where the conjecture is already known), and `lonelyRunner_seven_le_10` proves the `k = 7` inequality for all injective `v : Fin 7 → ℤ` with `1 ≤ v i ≤ 10` via `decide` over omitted triples with `q ≤ 24`. Rosenfeld's general $k = 7$ moving-runner check under an explicit velocity bound is not yet formalised.

## What Would Have to Be True to Finish

A formalisation of the statement and finite-case velocity-bound reductions, plus a refereed, human-readable proof for all $k$.

## Lean File

[`PostMillenniumProblems/Combinatorics/LonelyRunner.lean`](../PostMillenniumProblems/Combinatorics/LonelyRunner.lean)
