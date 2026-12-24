## Summary

Adds `studies/eight-row-bipartite-ramsey-multiplicity/`: a standalone Pure-`Init` Lean 4.36.0 development (27 public theorems, zero Mathlib imports) together with an exact-integer Python verification script for the exact eight-row bipartite Ramsey multiplicity.

## Theorem

For $n\ge0$ and $t\ge2$, let $M_8(n,t)$ be the minimum number of monochromatic copies of $K_{2,t}$ over red–blue edge-colourings of $K_{8,n}$, with the two-vertex part of $K_{2,t}$ on the eight-vertex side. Write $3n=14q+r$ with $0\le r<14$. Then for every $n\ge8$ and $t\ge2$,
$$
M_8(n,t)=56\binom qt+4r\binom q{t-1}
+4\binom{q-1}{t-2}\mathbf 1_{n\equiv5\pmod{14}}
+4\binom q{t-2}\mathbf 1_{n\equiv9\pmod{14}}.
$$
For $0\le n<8$, the values at $t=2$ are $0,0,0,2,4,12,18,30$ and higher multiplicities vanish. In `EightRowBipartiteRamsey.lean`, `copies t` sums $\binom{\ell}{t+2}$ over the 56 pair-and-colour codegrees and hence counts monochromatic copies of $K_{2,t+2}$; `exactEight` proves the formula for every $t\ge0$, equivalently every $K_{2,k}$ with $k\ge2$.

## Verification

- **Lean 4.36.0 (`lean -DwarningAsError=true`):** exit 0, zero warnings, `import Init` only; zero `sorry`, custom axioms, `native_decide` or `partial`.
- **Axiom audit:** all 27 public theorems depend on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Kernel replay:** `leanchecker -v` and `leanchecker --fresh` both exit 0.
- **Exact Python (`verify_eight_row_bipartite_ramsey.py`):** exact integer arithmetic, zero floats, zero AST `Assert` nodes. For every $0\le n\le70$ and $2\le t\le n+2$ it compares the explicit construction, a dual lower bound and the closed formula, with negative controls for the uncorrected formula at $n\in\{9,19\}$ and for a damaged seed block. Output `OK` is byte-identical across `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.

## Files

- `studies/eight-row-bipartite-ramsey-multiplicity/EightRowBipartiteRamsey.lean`
- `studies/eight-row-bipartite-ramsey-multiplicity/verify_eight_row_bipartite_ramsey.py`
- `studies/eight-row-bipartite-ramsey-multiplicity/README.md`
- `studies/eight-row-bipartite-ramsey-multiplicity/manifest.json`

## Novelty

The small rectangle values agree with Alm–Miller (arXiv:2611.19635, Table 2). Literature searches found no prior statement of the complete eight-row formula. Publication priority remains unverified; not peer reviewed.
