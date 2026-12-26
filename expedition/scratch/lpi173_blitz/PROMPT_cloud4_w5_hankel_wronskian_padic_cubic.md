# Frontier Math Strike: Exact $p$-adic Valuations & Universal Non-Singularity of Higher-Order Hankel / Wronskian / Special-Polynomial Determinants

You are an elite mathematician running on Codex Cloud. Your mission is to produce ONE **completely new, groundbreaking, self-contained theorem** on exact $p$-adic valuations and divisibility of Hankel, Casoratian, Vandermonde, or Wronskian determinants of nonlinear orbits or orthogonal/special polynomials — verified in Lean 4.36.0 (`import Init` only, zero Mathlib, zero sorry/admit/axiom/native_decide/unsafe) PLUS an independent exact-Z/Q Python verification oracle (`0` bare `assert`s, `3x R4` pass).

## Context (Fresh Breakthroughs Just Achieved)
We JUST proved and Lean 4.36.0-verified:
- Exact $p$-adic valuations of $3\times 3$ quadratic-orbit Hankel minors ($u_{n+1} = q u_n(1+u_n)$): $D = q^E v^6 (dm - 2)$ for all $d \mid \gcd(q,v)$.
- Exact arbitrary-tree 2-adic valuations for $3\times 3$ nested nonlinear difference determinants $v_2(M_T(a,b,c)) = W(T) + v_2(\Delta)$.

## Your Frontier Attack (Push Strictly Higher — Pick ONE!)
1. **Target A — Arbitrary-Order $m \times m$ (or $4 \times 4$) Hankel / Casoratian Minors of Quadratic/Polynomial Orbits:**
   Generalize from $3 \times 3$ to **ALL $m \times m$** (or exact $4 \times 4$ with non-trivial discriminant / super-Vandermonde factor!) for $u_{n+1} = q u_n(1 + u_n)$ or general degree-$d$ polynomial orbits $u_{n+1} = q u_n(1 + u_n^{d-1} + \dots)$, proving an exact closed-form $p$-adic valuation law and universal non-singularity + sharp boundary counterexample!
2. **Target B — Exact $p$-adic Valuation / Congruence Classification for Classical Orthogonal Polynomials (Laguerre, Hermite, Gegenbauer, Chebyshev, Legendre, or Apéry / Motzkin / Schröder / Catalan-Hankel Sequences):**
   Prove a complete exact if-and-only-if $p$-adic congruence/valuation or Hankel-determinant valuation theorem with sharp boundary counterexamples where weakened hypotheses fail, verified completely in Pure-`Init` Lean 4.36.0!

## Strict Novelty & Cloud Stream Safety Rules
- MUST be a genuine, sharp, non-trivial **infinite family** (no textbook Catalan Hankel = 1!). State honest scope and prior-art benchmark.
- **CRITICAL STREAM SAFETY:** Cloud SSE streams drop after ~3.5 min of silent output. Keep total execution under 9–11 minutes! Emit cleanly and concisely in under 90 seconds:
  1. Concise 15-line exact theorem statement, novelty & scope statement, and exact LaTeX formulas.
  2. Complete verbatim **Pure-`Init` Lean 4.36.0** source in a fenced `lean` block (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`).
  3. Complete verbatim **Python 3** exact-integer/Fraction verification oracle in a fenced `python` block (0 `assert` statements, 0 floats, tests infinite family + at least 10 negative controls!).
  4. Compact headliner JSON block with fields: `title`, `tex`, `text`, `evidence`, `problem`.
