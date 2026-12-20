# Frontier Research Strike (Cloud Wave 6-4): Exact Zero-Sum / Davenport / Erdős–Ginzburg–Ziv Thresholds or Word-Avoidance Extremals in Infinite 2-Parameter Families

We recently proved and verified end-to-end in Pure-`Init` Lean 4.36.0:
- Exact 3-support Davenport constant and complete near-extremal spectrum of centered integer rectangles $R = [-m, m] \times [-n, n] \setminus \{(0,0)\}$ ($2 \le m \le n$): $D^{(3)}(R) = 4mn - \delta(m,n)$ and $L > 4mn - 2m \iff L = 4mn - ij$.

## Your Objective
Discover and formally prove a **BRAND-NEW, SHARP, 2-PARAMETER INFINITE-FAMILY EXACT THEOREM** in zero-sum combinatorics or combinatorics on words:
- Option A (**Zero-Sum / Weighted Davenport / Cross-Number / Kemnitz-Type Exact Spectra**): Prove an exact 2-parameter formula (both lower-bound construction AND sharp upper-bound / inverse characterization!) for a weighted Davenport constant $D_A(C_n \times C_m)$, restricted-support zero-sum spectrum on finite abelian groups / lattice polygons (e.g., centered diamonds / $L_1$-balls / triangular lattices / non-cyclic $C_n \oplus C_{kn}$ with non-trivial weight sets $A$), OR
- Option B (**Exact 2-Parameter Word Combinatorics / Abelian-Power / Square-Free / Factor-Complexity Threshold**): Prove a sharp exact formula for an infinite 2-parameter extremal function (e.g., maximum length of an avoided pattern / Abelian-$k$-power-free word / distinct-subword extremal over structured alphabets with exact upper bound + explicit morphism/construction!).

## Requirements
1. Prove BOTH directions (exact upper bound + matching infinite construction / exact iff spectrum) in **standalone Pure-`Init` Lean 4.36.0** (`import Init`, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, compiles cleanly with `-DwarningAsError=true`).
2. Provide an independent **exact integer Python verification oracle** (`0` bare `assert`s, `0` floats, wide positive coverage + explicit negative controls).

## STREAM SAFETY DIRECTIVE (CRITICAL!)
Keep total thinking + verification under **9–10 minutes** so the cloud stream NEVER disconnects! Emit your final response cleanly in `<90 seconds` containing:
1. A concise 12-line theorem & novelty summary with exact LaTeX.
2. Complete verbatim Pure-`Init` Lean 4.36.0 file in a fenced ```lean block.
3. Complete verbatim exact Python oracle (`0` bare asserts) in a fenced ```python block.
4. Concise headliner JSON (`title`, `tex`, `text`, `evidence`, `problem`).
