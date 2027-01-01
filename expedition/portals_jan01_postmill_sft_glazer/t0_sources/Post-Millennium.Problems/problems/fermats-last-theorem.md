# Fermat's Last Theorem

## Statement

For every integer $n \ge 3$ and nonzero integers $a, b, c \in \mathbb{Z}$, $a^n + b^n \neq c^n$.

## Why It Matters

Solved by Wiles and Taylor–Wiles (1995); the remaining frontier here is full formalisation in Lean 4 (Mathlib already states `FermatLastTheorem` for all $n \ge 3$ and proves $n = 3$ and $n = 4$).

## Current State

**Reduction to odd primes formalised** (`flt_of_four_and_odd_prime` and `flt_of_odd_prime` proved `sorry`-free, together with `flt_three` and `flt_four` from Mathlib; what remains is `FermatLastTheoremFor p` for odd primes $p \ge 3$).

## What Would Have to Be True to Finish

Full formalisation of the general proof for all $n \ge 3$ in Lean 4.

## Lean File

[`PostMillenniumProblems/NumberTheory/FermatLastTheorem.lean`](../PostMillenniumProblems/NumberTheory/FermatLastTheorem.lean)
