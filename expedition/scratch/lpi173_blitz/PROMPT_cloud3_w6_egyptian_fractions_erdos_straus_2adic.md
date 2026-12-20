# Frontier Research Strike (Cloud Wave 6-3): Exact Prime/Modular Obstructions & Sharp Thresholds for Multi-Term Egyptian Fractions & Reciprocal Coloring

We recently discovered and verified in Pure-`Init` Lean 4.36.0:
- Mixed linear–reciprocal Rado numbers: $F(k,\ell) = k\ell + k - 1$ on infinite arithmetic progressions, AND a **prime-endpoint denominator obstruction** forcing the sharp jump $F(4, \ell) = 4\ell + 4$ whenever $\ell \ge 13$ is odd and $4\ell + 3$ is prime (disproving eventual equality!).
- Exact 2-adic divided-difference & nested nonlinear tree Vandermonde valuations.

## Your Objective
Push this exact reciprocal-denominator obstruction mechanism into a **BRAND-NEW, INFINITE-FAMILY EXACT THEOREM** on **Egyptian fractions / unit-fraction sums / reciprocal Rado or Erdős–Graham coloring thresholds**:
- Option A: Generalize the **prime-endpoint & semiprime-endpoint jump theorem** to **ALL $k \ge 4$** (or exact characterization of the jump set $\{ \ell : F(k,\ell) = k\ell + k \}$ vs $k\ell + k - 1$, AND/OR resolve the **even-$\ell$** mixed Rado exact formula $F(k, 2m)$ for infinite families!); OR
- Option B: Settle an exact infinite-family threshold for **distinct-denominator $r$-color unit-fraction Rado / Erdős–Graham / Sierpiński–Schinzel Egyptian fraction representations** (e.g., exact minimal $N(a,b,k)$ or exact modular/prime-power obstruction + explicit parametric representation family covering every remaining residue class!).

## Requirements
1. Prove the complete infinite-family theorem (both obstruction/lower bound AND matching construction/upper bound!) in **standalone Pure-`Init` Lean 4.36.0** (`import Init`, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, compiles cleanly with `-DwarningAsError=true`).
2. Provide an independent **exact rational/integer Python verification oracle** (`0` bare `assert`s, `0` floats, wide positive coverage + explicit negative controls).

## STREAM SAFETY DIRECTIVE (CRITICAL!)
Keep total thinking + verification under **9–10 minutes** so the cloud stream NEVER disconnects! Emit your final response cleanly in `<90 seconds` containing:
1. A concise 12-line theorem & novelty summary with exact LaTeX.
2. Complete verbatim Pure-`Init` Lean 4.36.0 file in a fenced ```lean block.
3. Complete verbatim exact Python oracle (`0` bare asserts) in a fenced ```python block.
4. Concise headliner JSON (`title`, `tex`, `text`, `evidence`, `problem`).
