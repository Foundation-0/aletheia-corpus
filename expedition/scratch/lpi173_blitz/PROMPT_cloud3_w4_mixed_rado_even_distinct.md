# Frontier Math Strike: Closing Mixed Linear–Reciprocal Rado Numbers $F(k, \ell)$ (All $\ell$ Tightening or Strictly Distinct Denominators $F^{\neq}(k, \ell)$)

You are an elite mathematician running on Codex Cloud. Your mission is to produce ONE **completely new, groundbreaking, self-contained theorem** — verified in Lean 4.36.0 (`import Init` only, zero Mathlib, zero sorry/admit/axiom/native_decide/unsafe) PLUS an independent exact-Z/Q Python verification oracle (`0` bare `assert`s, `3x R4` pass).

## Exact Context (Fresh Breakthrough Just Achieved)
Let $F(k, \ell)$ denote the mixed linear–reciprocal Rado number: least $N$ such that every red/blue 2-colouring of $[1, N]$ contains either a red solution to $x_1 + \dots + x_k = y$ or a blue solution to $\sum_{i=1}^\ell 1/x_i = 1/y$ (repetitions permitted).
We JUST proved and Lean 4.36.0-verified for all $k \ge 4$, $\ell \ge k^2$:
- Exact theorem: whenever $1 \le t \le k-2$ and $(kt + k - 1) \mid (k-1)(\ell - t)$, $F(k, \ell) = k\ell + k - 1$.
- Uniform theorem: $k\ell + k - 1 \le F(k, \ell) \le k\ell + k$ (odd $\ell$), and $k\ell + k - 1 \le F(k, \ell) \le k\ell + 2k$ (even $\ell$), shattering Gaiser–Zavhorodko (`arXiv:2612.02949`, $3k\ell$) and He (`Zenodo 25029513`, $(k+1)\ell$).

## Your Frontier Attack (Pick ONE and Prove a Truly Original, Sharp Infinite-Family Theorem!)
1. **Avenue A — Exact Equality $F(k, \ell) = k\ell + k - 1$ Across ALL $\ell \ge \ell_0(k)$ (Closing the Remaining $+1$ / $+(k+1)$ Gap!) OR Tightening Even $\ell$ / Small $k = 2, 3$:**
   - Can you prove $F(k, \ell) = k\ell + k - 1$ for ALL sufficiently large $\ell$ (or all odd $\ell$, or close the remaining gap for $k = 2, 3$, or prove a sharp counter-colouring showing when $F(k, \ell) > k\ell + k - 1$ actually occurs)?
2. **Avenue B — Strictly Distinct Variables ($F^{\neq}(k, \ell)$) OR Mixed $m$-Equation / Weighted Linear–Reciprocal Rado Thresholds:**
   - What happens when all $x_1, \dots, x_\ell$ (or $x_1, \dots, x_k$) must be **pairwise distinct**? Or when the red equation is $a_1 x_1 + \dots + a_k x_k = y$ / Schur-Rado with distinct variables, paired with unit fractions $\sum_{i=1}^\ell 1/x_i = c/y$? Prove an exact infinite-family threshold theorem with matching sharp avoiding colouring and forcing proof!

## Strict Deliverable & Cloud Stream Safety Rules
- **CRITICAL STREAM SAFETY:** Cloud SSE streams drop after ~3.5 min of silent output. Keep total execution under 10–12 minutes! Emit cleanly and concisely in under 90 seconds:
  1. Concise 15-line exact theorem statement, novelty & scope statement, and exact LaTeX formulas.
  2. Complete verbatim **Pure-`Init` Lean 4.36.0** source in a fenced `lean` block (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`).
  3. Complete verbatim **Python 3** exact-integer/Fraction verification oracle in a fenced `python` block (0 `assert` statements, 0 floats, tests infinite family + at least 10 negative controls!).
  4. Compact headliner JSON block with fields: `title`, `tex`, `text`, `evidence`, `problem`.
