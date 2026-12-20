# Frontier Research Strike (Cloud Wave 8-3): Exact 2-Parameter Multicolor / Shifted Distinct Rado or Graph-Ramsey Thresholds

We have already settled:
- 2-color distinct Rado $x + y = z + kw$ for ALL $k \ge 1$ (Towell's 4th Conjecture complete!).
- 2-color shifted distinct weighted Schur $x + ky = z$ on $[s, N]$: $D_k(s) = (k^2 + 3k + 1)s + k + 2$.
- Mixed linear–reciprocal Rado $F(k,\ell) = k\ell + k - 1$ & prime-endpoint jump $F(4,\ell) = 4\ell + 4$.

## Your Objective
Discover and formally prove a **BRAND-NEW, SHARP, 2-PARAMETER INFINITE-FAMILY EXACT RAMSEY / RADO THRESHOLD** distinct from all three above:
- Option A (**Distinct-Variable 2-Color Rado for a NEW Equation Family**): e.g., $x + ay = bz + cw$, or $ax + by = cz$ (non-unit coefficients!), or 4-variable distinct Schur $x_1 + x_2 + x_3 = kw$ (with shifted interval $[s, N]$!), or **3-color distinct weighted Schur** $x + ky = z$ on $[1, N]$; OR
- Option B (**Exact 2-Parameter Graph-Ramsey / Induced / Bipartite / Star–Book–Wheel Ramsey Number**): exact formula for $R(G_1, G_2)$ or $R_{\text{bip}}(H_1, H_2)$ across an infinite 2-parameter family with BOTH explicit avoiding coloring AND finite forcing proof!

## Requirements
1. Prove BOTH the avoiding lower-bound coloring AND the matching upper-bound forcing proof in **standalone Pure-`Init` Lean 4.36.0** (`import Init`, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, `-DwarningAsError=true`).
2. Provide an independent **exact integer Python verification oracle** (`0` bare `assert`s, `0` floats, positive families + negative boundary controls).

## STREAM SAFETY DIRECTIVE (CRITICAL!)
Keep total run under **9–10 minutes** so the cloud stream NEVER disconnects! **NEVER use chatgpt.com/space or canvas links — paste ALL code directly inline!** Emit cleanly in `<90 seconds`:
1. Concise 12-line theorem & novelty summary with exact LaTeX.
2. Complete verbatim Pure-`Init` Lean 4.36.0 file inline in a fenced ```lean block.
3. Complete verbatim exact Python oracle (`0` bare asserts) inline in a fenced ```python block.
4. Concise headliner JSON (`title`, `tex`, `text`, `evidence`, `problem`).
