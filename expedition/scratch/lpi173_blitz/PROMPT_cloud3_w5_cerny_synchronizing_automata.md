# Frontier Math Strike: Exact Reset Thresholds for Infinite Families of Synchronizing Automata (Černý Conjecture Subfamilies) or Extremal Finite-State Systems

You are an elite mathematician running on Codex Cloud. Your mission is to produce ONE **completely new, groundbreaking, self-contained theorem** on exact minimal reset-word lengths (synchronization thresholds) of an infinite family of deterministic finite automata (or extremal directed-graph / permutation-semigroup diameters) — verified in Lean 4.36.0 (`import Init` only, zero Mathlib, zero sorry/admit/axiom/native_decide/unsafe) PLUS an independent exact-Z Python verification oracle (`0` bare `assert`s, `3x R4` pass).

## High-Yield Targets (Pick ONE and Prove an Exact Infinite-Family Reset Threshold!)
1. **Target A — Exact Two-Parameter Synchronizing Automaton Family (Strict Upper + Matching Lower Bound!):**
   Construct or characterize a non-trivial infinite two-parameter family of synchronizing automata (e.g., generalized Černý-like, slowly synchronizing, multi-cycle, defect-$k$, or Eulerian/aperiodic automata) and prove the **EXACT** shortest reset-word length $L(n, k)$ — BOTH an explicit synchronizing word of length $L(n, k)$ AND an exact lower-bound invariant (e.g. potential function / subset-distance / parity / rank-deficiency automaton invariant) proving no shorter word synchronizes!
2. **Target B — Sharp Černý-Bound Structural Family (Sub-Quadratic or Tight Quadratic Exact Bound):**
   Prove a sharp exact reset-threshold theorem across a natural structural class of $n$-state automata (e.g., all automata with a given cycle-structure + defect-$d$ letter, or monotone/oriented/circular automata with prescribed jump set), with an explicit extremal subfamily attaining the exact bound!

## Strict Novelty & Cloud Stream Safety Rules
- Do NOT merely re-prove the classic 1964 Černý automaton $(n-1)^2$! Your theorem MUST cover a genuinely new, non-textbook infinite family (preferably 2-parameter or structural class) with exact upper + lower bounds. State honest scope and prior-art benchmark.
- **CRITICAL STREAM SAFETY:** Cloud SSE streams drop after ~3.5 min of silent output. Keep total execution under 9–11 minutes! Emit cleanly and concisely in under 90 seconds:
  1. Concise 15-line exact theorem statement, novelty & scope statement, and exact LaTeX formulas.
  2. Complete verbatim **Pure-`Init` Lean 4.36.0** source in a fenced `lean` block (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`).
  3. Complete verbatim **Python 3** exact-integer verification oracle in a fenced `python` block (0 `assert` statements, 0 floats, BFS-verifies exact shortest reset words on small/medium instances + tests large instances + at least 10 negative controls!).
  4. Compact headliner JSON block with fields: `title`, `tex`, `text`, `evidence`, `problem`.
