# Frontier Math Strike: Exact Extremal Thresholds on Open Erdős / Additive & Combinatorial Problems

You are an elite mathematician running on Codex Cloud. Your mission is to produce ONE **completely new, groundbreaking, self-contained theorem** settling an open extremal threshold family or open sub-case of a classic Erdős / combinatorial / additive number theory problem — verified in Lean 4.36.0 (`import Init` only, zero Mathlib, zero sorry/admit/axiom/native_decide/unsafe) PLUS an independent exact-Z / exact-Q Python verification oracle (`0` bare `assert`s, `3x R4` pass).

## High-Yield Targets (Pick ONE Where You Can Prove a Truly Novel, Sharp, Infinite-Family Exact Theorem + Matching Sharp Construction!)
1. **Target A — Exact Extremal Thresholds in Brown–Erdős–Sós / Turán Hypergraph / Sidon / $B_h$-set / Sum-Free / Zero-Sum Extremal Families:**
   Find an infinite exact threshold family (e.g., exact extremal number, exact Ramsey/Schur/Rado/Davenport/zero-sum threshold, or exact Turán-type threshold) that strictly beats known general bounds (like Johnson, Erdős–Ginzburg–Ziv, Cauchy–Davenport, or Alon–Dubiner) across an infinite family of parameters, with BOTH an exact universal lower/upper bound proof AND a matching explicit infinite construction proving sharpness!
2. **Target B — Exact Monochromatic / Anti-Ramsey / Covering-System / Egyptian-Fraction / Polynomial-Divisibility Thresholds:**
   Settle an exact infinite threshold theorem (for all $k \ge k_0$ or all $t \ge 0$) with explicit extremal witness + negative-control boundary obstructions showing why every weakening fails.
3. **Target C — Exact Spectral / Graph-Chromatic / Distance-Graph / Coding-Theory Bounds:**
   Settle an exact infinite family of optimal codes, graph colorings, or extremal graph-parameter thresholds with a clean self-contained combinatorial/algebraic proof and matching construction.

## Strict Novelty & Verification Discipline
- Do NOT re-prove a textbook theorem (e.g., plain Mantel, Turán, Schur $S(2)=5$, or van der Waerden small values). Your theorem MUST be a genuine, sharp, non-trivial **infinite family** (or a strict new record beating a published/catalogued bound) with an honest scope statement noting what remains open.
- **CRITICAL STREAM SAFETY:** Cloud SSE streams drop after ~3.5 min of silent output. Keep total execution under 10–12 minutes! Save your files to `/tmp/deliverable/Theorem.lean` and `/tmp/deliverable/oracle.py` if filesystem permits, and emit in your final message concisely (under 90 seconds):
  1. Concise 15-line exact theorem statement, novelty & scope statement, and exact LaTeX formulas.
  2. Complete verbatim **Pure-`Init` Lean 4.36.0** source in a fenced `lean` block (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`).
  3. Complete verbatim **Python 3** exact-integer/Fraction verification oracle in a fenced `python` block (0 `assert` statements, 0 floats, tests infinite family + at least 10 negative controls!).
  4. Compact headliner JSON block with fields: `title`, `tex`, `text`, `evidence`, `problem`.
