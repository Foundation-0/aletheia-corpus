# Frontier Research Strike (Cloud Wave 6-1): Even-$k$ Distinct-Difference Rado Numbers (Towell's 4th Conjecture Completion)

We have ALREADY proved and formally verified in Pure-`Init` Lean 4.36.0 BOTH odd classes of Towell's 4th Conjecture on the 2-color distinct-variable Rado number $R_2^{\neq}(k)$ of the equation $x_1 + x_2 + \dots + x_{k-1} = x_k$ (or exact distinct-variable Schur/Rado equation matching Towell's 4th Conjecture):
- For $k = 4t - 1$ ($t \ge 3$): $R_2^{\neq}(4t - 1) = 4t^2 + 2t + 1 = (k^2 + 4k + 7)/4$ (sharp at $t=2$).
- For $k = 4t + 1$ ($t \ge 2$): $R_2^{\neq}(4t + 1) = 4t^2 + 6t + 3 = (k^2 + 4k + 7)/4$.

## Your Objective
Complete the **EVEN-$k$ CLASSES** ($k = 4t$ and/or $k = 4t + 2$, or ALL even $k \ge k_0$) of the exact 2-color distinct-variable Rado number $R_2^{\neq}(k)$ (or its closely related open $r$-color / distinct-variable linear Rado family if even $k$ reduces cleanly):
1. Determine the **exact closed-form formula** for $R_2^{\neq}(2m)$ (or both $k = 4t$ and $k = 4t+2$) for all sufficiently large $t \ge t_0$, find the EXACT minimal threshold $t_0$, and verify the exact small-case boundary exceptions if any!
2. Construct BOTH:
   - An explicit **2-coloring of $[1, N-1]$** avoiding monochromatic distinct solutions (exact lower bound), AND
   - An explicit **finite forcing-equation certificate** forcing a monochromatic distinct solution in $[1, N]$ for EVERY $t \ge t_0$ (exact upper bound)!
3. Prove the complete exact formula end-to-end in **standalone Pure-`Init` Lean 4.36.0** (`import Init`, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, compiles cleanly with `-DwarningAsError=true`).
4. Provide an independent **exact integer Python verification oracle** (`0` bare `assert`s, `0` floats, testing positive witnesses across a wide range of $t$ plus explicit negative controls / boundary sharpness!).

## STREAM SAFETY DIRECTIVE (CRITICAL!)
Keep total thinking + verification under **9–10 minutes** so the cloud stream NEVER disconnects! Emit your final response cleanly in `<90 seconds` containing:
1. A concise 12-line theorem & novelty summary with exact LaTeX.
2. Complete verbatim Pure-`Init` Lean 4.36.0 file in a fenced ```lean block.
3. Complete verbatim exact Python oracle (`0` bare asserts) in a fenced ```python block.
4. Concise headliner JSON (`title`, `tex`, `text`, `evidence`, `problem`).
