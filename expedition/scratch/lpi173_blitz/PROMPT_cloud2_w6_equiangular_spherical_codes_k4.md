# Frontier Research Strike (Cloud Wave 6-2): Universal Exact Spectral / Coordinate-Moment Obstructions for Equiangular Tight Frames, Spherical Designs & Zarankiewicz/Turán Matrices

We recently proved two ultra-clean, zero-axiom/Pure-`Init` discrete-geometry/spectral breakthroughs:
1. Hilbert-Book exact obstruction: for $A \in \mathbb{Z}_{\ge 0}^{n\times r}$ with row $\ell_2^2 \le D^2$ and $\|Ax - t\mathbf{1}\|^2 > 2D^2\|x\|^2$, simple coordinate tests $x = k e_j, t = D$ force $n(r-1) > 2r^2 \implies n \ge \max(9, 2r+3)$ with **ZERO axioms** in Lean 4.36.0!
2. Schatten-4 / 4-cycle Ramsey optimality lock $2A \ge R > U$ and multi-level Krein/cut-cone separation (`115` Lean theorems).

## Your Objective
Discover and formally prove a **BRAND-NEW, SHARP, INFINITE-FAMILY EXACT THEOREM** in discrete spectral combinatorics / extremal matrix theory (choose the sharpest, cleanest genuinely open or record-breaking theorem among):
- Exact universal lower/upper bounds & infinite explicit constructions for **integer/bipartite Zarankiewicz or $C_4$-free / $K_{2,t}$-free incidence matrices** or **equiangular / two-distance signed unit-norm frames & Seidel matrices** with exact rigidity / uniqueness / non-existence obstructions for an infinite parameter family; OR
- Exact universal **Schatten-$4$ / fourth-moment / Gram-matrix obstruction theorem** settling an infinite extremal family of signed graphs, conference/Hadamard-adjacent matrices, or spherical two-distance sets (with BOTH exact universal lower bound AND matching explicit infinite construction / sharp gap certificate!).

## Requirements
1. Prove BOTH the universal obstruction AND the sharp matching construction (or exact tight gap witness) in **standalone Pure-`Init` Lean 4.36.0** (`import Init`, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, compiles cleanly with `-DwarningAsError=true`).
2. Provide an independent **exact integer/rational Python verification oracle** (`0` bare `assert`s, `0` floats, positive families + negative boundary controls).
3. Be completely honest on novelty & scope (no overclaiming; state clearly what is exact/infinite vs finite).

## STREAM SAFETY DIRECTIVE (CRITICAL!)
Keep total thinking + verification under **9–10 minutes** so the cloud stream NEVER disconnects! Emit your final response cleanly in `<90 seconds` containing:
1. A concise 12-line theorem & novelty summary with exact LaTeX.
2. Complete verbatim Pure-`Init` Lean 4.36.0 file in a fenced ```lean block.
3. Complete verbatim exact Python oracle (`0` bare asserts) in a fenced ```python block.
4. Concise headliner JSON (`title`, `tex`, `text`, `evidence`, `problem`).
