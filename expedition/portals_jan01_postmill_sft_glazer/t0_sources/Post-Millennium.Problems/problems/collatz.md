# Collatz Conjecture

## Statement

Define $T(n) = n/2$ if $n$ is even and $3n + 1$ if $n$ is odd. For every positive integer $n \ge 1$, there exists $k \in \mathbb{N}$ such that $T^k(n) = 1$.

## Why It Matters

One of the simplest-to-state open problems in number theory and discrete dynamical systems, with verified computational ranges and Tao's almost-all-orbits result.

## Current State

**Statement formalised** (`CollatzConjecture`, plus `collatz_cycle_three`, `collatz_verified_le_10`, `collatz_verified_le_20`, `collatz_verified_le_26`, `collatz_range_extend`, `collatz_verified_le_50`, `collatz_verified_le_100` and `collatz_pow_two`, all `sorry`-free). The range checks are finite and sit far inside the range where the conjecture is already verified, so they exercise the machinery rather than bearing on the conjecture. `collatz_verified_le_100` uses an explicit descent witness per `n` in `(50, 100]` and a module-level `maxRecDepth`, because `decide` on the existential alone exceeds the kernel's default recursion depth.

## What Would Have to Be True to Finish

A formalisation of the statement and verified-range lemmas, plus a refereed, human-readable proof for all $n \ge 1$.

## Lean File

[`PostMillenniumProblems/NumberTheory/Collatz.lean`](../PostMillenniumProblems/NumberTheory/Collatz.lean)
