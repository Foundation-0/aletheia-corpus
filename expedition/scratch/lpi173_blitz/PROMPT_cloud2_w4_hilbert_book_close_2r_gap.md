# Frontier Math Strike: Sharpening the Exact Slope-2 Hilbert-Book Signed-Inertia Bound ($n_{\min}(r) \le 2r + 3$ Down to Small $r$, or $2r + 2$ / Universal Lower Bound $2r + c$)

You are an elite mathematician running on Codex Cloud. Your mission is to produce ONE **completely new, groundbreaking, self-contained theorem** — verified in Lean 4.36.0 (`import Init` only, zero Mathlib, zero sorry/admit/axiom/native_decide/unsafe) PLUS an independent exact-Z/Q Python verification oracle (`0` bare `assert`s, `3x R4` pass).

## Exact Context (Fresh Breakthroughs Just Achieved)
We study the minimal arm count $n_{\min}(r)$ for rational Hilbert-Book signed-inertia realizations of $r$ negative modes (equivalent to a matrix $A \in \mathbb{Z}^{n \times r}$ with nonnegative entries, every row squared norm $\le D^2$, and uniform coercive quadratic lower bound $\|Ax - t\mathbf{1}\|^2 > 2D^2 \|x\|^2$ for $(x,t)\neq(0,0)$, yielding correlations $F = -A/D$ with positive-definite Schur complement / Hilbert-Book cone realization):
- Exact small minima (`Foundation-0/math0#203`): $n_{\min}(1..7) = (11, 14, 16, 19, 20, 22, 24)$.
- Just now (`cloud1_w3`), we achieved **eventual exact slope 2**: $n_{\min}(r) \le 2r + 3$ for every $r \ge 1369$, via an explicit $(2r+3)\times r$ three-moment integer matrix $A$ stacking $D I_r$, $M_{ij} = (D+1)\delta_{ij} + 2(i-j)^2 - 2$, and 3 moment rows $(C+dj, C+dj^2, C-d(j+j^2))$ satisfying
  $$\|Ax - t\mathbf{1}\|^2 \ge (2D^2 + 2D - 12)\|x\|^2 + 2t^2.$$

## Your Frontier Attack (Pick the Sharpest Possible Breakthrough!)
1. **Avenue A — Crush the Threshold $r \ge 1369$ Down to Small $r$ AND/OR Break Below $2r + 3$ (to $2r + 2$ or $2r + 1$!):**
   - Why did the three-moment construction need $r \ge 1369$ (from $R = \lfloor\sqrt{r}\rfloor + 2$)? Can an exact centered/Chebyshev/signed-moment or 2-row moment construction achieve **$n_{\min}(r) \le 2r + 3$ (or even $2r + 2$ / $2r + 1$!) for ALL $r \ge r_0$ with tiny $r_0$ (e.g. $r_0 \le 10$ or $r_0 \le 25$)**?!
   - Better yet: can a **2-extra-row** construction achieve **$2r + 2$** (or even $2r + 1$!) asymptotically, OR can you prove an **EXACT UNIVERSAL LOWER BOUND** showing $2r + c$ is impossible for some $c$ (e.g., $n_{\min}(r) \ge 2r + 1$ or $2r + 2$ or $2r + 3$ under the exact row-norm and nonnegativity constraints)?
2. **Avenue B — Exact Sharp Constant-Term Characterization ($2r + c_*$):**
   Prove BOTH a sharper constructive upper bound AND a matching (or tight within 1–2) universal lower bound in Pure-`Init` Lean 4.36.0!

## Strict Deliverable & Cloud Stream Safety Rules
- **CRITICAL STREAM SAFETY:** Cloud SSE streams drop after ~3.5 min of silent output. Keep total execution under 10–12 minutes! Emit cleanly and concisely in under 90 seconds:
  1. Concise 15-line exact theorem statement, novelty & scope statement, and exact LaTeX formulas.
  2. Complete verbatim **Pure-`Init` Lean 4.36.0** source in a fenced `lean` block (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`).
  3. Complete verbatim **Python 3** exact-integer/Fraction verification oracle in a fenced `python` block (0 `assert` statements, 0 floats, tests infinite family + at least 10 negative controls!).
  4. Compact headliner JSON block with fields: `title`, `tex`, `text`, `evidence`, `problem`.
