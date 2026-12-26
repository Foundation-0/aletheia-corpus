## Summary

Adds `studies/even-row-bipartite-ramsey-multiplicity/`. It contains a standalone Pure-`Init` Lean 4.36.0 development with 53 public theorems and no Mathlib, plus an exact-integer Python verifier. It extends the six-row (#250) and eight-row (#264) studies to a **universal lower bound for every even number of rows** and to **exact laws at ten rows (every width) and twelve rows (every width ≥ 12)**.

Throughout, $M_{2k}(n,t)$ is the minimum number of monochromatic $K_{2,t}$ over red–blue colourings of $K_{2k,n}$. As in #250 and #264, the two-vertex part of $K_{2,t}$ lies on the $2k$-vertex side.

## Theorems

- **Universal lower bound, every k** (`EvenRows.formulaBound`, `EvenRows.oddBound`, `EvenRows.all_iff_rectangles`).
  - The bound combines a mass bound from balanced columns, discrete convexity, and an odd-width hinge correction.
  - For odd $k$ the correction carries a parity increment, proved by a cut-parity argument: a balanced column with $u$ red rows on one side of a $k|k$ cut contributes $u(k-u)$ cross red pairs, which is even when $k$ is odd.
  - The bound is attained by every colouring with the predicted three-level codegree profile, for all $t$ at once.
  - In closed form, the corrections sit on $n\equiv4j+1 \pmod{4k-2}$ for $1\le j\le k-2$, with coefficient $k\min(j,k-1-j)+[k,j\text{ odd}]$.
- **Ten rows, every width** (`EvenRows.Ten.exactTenAll`). Write $2n=9q+r$ with $0\le r<9$. For $n\ge10$:
  $$M_{10}(n,t)=90\tbinom qt+10r\tbinom q{t-1}+6\tbinom{q-1}{t-2}\mathbf 1_{n\equiv5}+10\tbinom{q-1}{t-2}\mathbf 1_{n\equiv9}+6\tbinom q{t-2}\mathbf 1_{n\equiv13}\pmod{18}.$$
  For $n=0,\dots,9$ the rectangle minima are $0,0,0,4,8,20,30,54,72,104$. All higher minima vanish except $M_{10}(9,3)=12$.
- **Twelve rows, n ≥ 12** (`EvenRows.Twelve.exactTwelve`). Write $5n=22q+r$ with $0\le r<22$:
  $$M_{12}(n,t)=132\tbinom qt+6r\tbinom q{t-1}+6\tbinom{q-1}{t-2}\mathbf 1_{n\equiv5}+12\tbinom{q-1}{t-2}\mathbf 1_{n\equiv9}+12\tbinom q{t-2}\mathbf 1_{n\equiv13}+6\tbinom q{t-2}\mathbf 1_{n\equiv17}\pmod{22}.$$
- **Simultaneous optimality** (`EvenRows.Ten.optimal_iff` for $n\ge10$, `EvenRows.Twelve.optimal_iff` for $n\ge12$). A colouring minimises rectangles if and only if it minimises $K_{2,t}$ for every $t\ge2$ at once.

## Verification

- **Lean 4.36.0, `-DwarningAsError=true`:** exit 0, no warnings, `import Init` only. No `sorry`, custom axioms, `native_decide` or `partial`.
- **Axiom audit:** `#print axioms` was run on all 53 public theorems. Each depends on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Kernel replay:** `leanchecker -v` and `leanchecker --fresh` both exit 0.
- **Exact Python (`verify_even_row_bipartite_ramsey.py`):** integers only, with zero float nodes, true divisions or `assert` statements. It reads the seed tables from the Lean source and checks:
  - 54,264 pair hinge checks;
  - 230,211 closed-form comparisons for $k=2,\dots,66$;
  - 12,475 constructed $(k,n,t)$ cases.

  Negative controls cover a one-bit-damaged block, the width-nine gap (100 < 104) and the parity increment. Stdout is byte-identical under `python3 -I -B`, `-I -O -B` and `-I -B -W error`.

## Scope and novelty

- Exactness for general $k$ is **not** claimed. A paper construction gives eventual exactness for $n\ge n_0(k)=O(k^4)$, but it is not formalised.
- A paper calculation shows that the transposed rectangle bound beats the row formula at $n=2k-1$ for every $k\ge4$. The case $k=5$, $n=9$ is proved in Lean.
- The small values up to eight rows agree with Alm–Miller (arXiv:2611.19635, Table 2), which does not cover ten or twelve rows. No prior statement of these formulas was found in the literature searched. Priority is unverified, and the work is not peer reviewed.
- **Overlap:** the universal lower bound specialises to the lower bounds of the open pull requests #250 and #264. Their exact laws are not re-proved here.
