# Frontier Math Strike: Complete Towell's Fourth Conjecture — Exact Distinct-Variable Rado Number $R_2^{\neq}(k)$ for $x + y = z + kw$ ($k \equiv 1 \pmod 4$ and/or Even $k$)

You are an elite mathematician running on Codex Cloud. Your mission is to produce ONE **completely new, groundbreaking, self-contained theorem** — verified in Lean 4.36.0 (`import Init` only, zero Mathlib, zero sorry/admit/axiom/native_decide/unsafe) PLUS an independent exact-Z Python verification oracle (`0` bare `assert`s, `3x R4` pass).

## Exact Context (Fresh Breakthrough Just Achieved)
Let $R_2^{\neq}(k)$ be the least integer $N$ such that every 2-colouring of $[1, N]$ contains pairwise distinct monochromatic integers $x, y, z, w$ satisfying
$$x + y = z + kw.$$
We JUST proved and Lean 4.36.0-verified the exact infinite subfamily $k = 4t - 1$ ($t \ge 3$) of Towell's fourth conjecture (March 2026, Zenodo `19154853`):
$$R_2^{\neq}(4t-1) = 4t^2 + 2t + 1 = \frac{k^2 + 4k + 7}{4},$$
with sharp avoiding colouring of $[1, 4t^2+2t]$ having red set $[1, 2t] \cup \{4t-1, 8t-2\}$ (and blue complement), via 66 parametrically valid equations on at most 21 integers!

## Your Mission
1. **Primary Target ($k \equiv 1 \pmod 4$, i.e. $k = 4t + 1$ for all $t \ge t_0$):**
   Derive and prove the EXACT formula for $R_2^{\neq}(4t+1)$ for all $t \ge t_0$ (with BOTH the exact sharp avoiding 2-colouring of $[1, R_2^{\neq}(4t+1)-1]$ AND the finite parametric forcing proof on $O(1)$ integers proving no avoiding 2-colouring exists on $[1, R_2^{\neq}(4t+1)]$!). Check the sharpness threshold $t_0$ explicitly (testing $t = t_0 - 1$ as a negative control!).
2. **Bonus / Secondary Target (Even $k$, e.g. $k = 4t$ or $k = 4t + 2$, OR unified formula for all odd $k \ge k_0$!):**
   If you can ALSO settle $k \equiv 0 \pmod 4$ or $k \equiv 2 \pmod 4$ (or prove a unified theorem covering ALL $k \equiv 1 \pmod 4$ AND another residue class!), include it in the same Pure-`Init` Lean 4.36.0 file!

## Strict Deliverable & Cloud Stream Safety Rules
- **CRITICAL STREAM SAFETY:** Cloud SSE streams drop after ~3.5 min of silent output. Keep total execution under 10–12 minutes! Emit cleanly and concisely in under 90 seconds:
  1. Concise 15-line exact theorem statement, novelty & scope statement, and exact LaTeX formulas.
  2. Complete verbatim **Pure-`Init` Lean 4.36.0** source in a fenced `lean` block (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`, compiles cleanly with `lean -DwarningAsError=true` if Lean is installed).
  3. Complete verbatim **Python 3** exact-integer verification oracle in a fenced `python` block (0 `assert` statements, 0 floats, tests infinite family up to large $t$, tests SAT/exhaustive small $k$ cases, + at least 10 negative controls!).
  4. Compact headliner JSON block with fields: `title`, `tex`, `text`, `evidence`, `problem`.
